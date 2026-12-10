"""Persistent world-state of the economy testbed.

The world holds the stores a typical MMO back end splits across services
(per-shard character databases, a mail store, an auction store) plus an
economy ledger of sources and sinks.  Every mutation goes through a
transaction (`World.txn`) that logs an undo entry, so

* an operation is atomic exactly when its writes sit in one transaction;
  a flawed service splits them across several, with scheduler yields in
  between, which is where races and crashes bite;
* an optional *gate* sees each transaction's op log and the post-state and
  can veto it -- the hook where an AEGIS-style consistency gate plugs in.
"""

from __future__ import annotations

import copy
from contextlib import contextmanager
from dataclasses import dataclass, field
from typing import Callable, Iterator, Protocol

INT32_MAX = 2**31 - 1
INT32_MIN = -(2**31)

STORES = ("shards", "mail", "auction", "item_type", "ledger", "alias")


def wrap_int32(v: int) -> int:
    """Value as stored in a signed 32-bit gold column."""
    return (v - INT32_MIN) % 2**32 + INT32_MIN


@dataclass
class Char:
    gold: int = 0
    items: set[str] = field(default_factory=set)

    def copy(self) -> "Char":
        return Char(self.gold, set(self.items))


@dataclass
class Mail:
    to: str
    frm: str
    items: tuple[str, ...] = ()
    gold: int = 0
    due: int = 0  # delivery time: invisible to the recipient and unclaimable before it


@dataclass
class Listing:
    seller: str
    item: str
    price: int
    state: str = "active"  # active | sold | cancelled


@dataclass(frozen=True)
class LedgerEntry:
    kind: str  # mint_item | sink_item | mint_gold | sink_gold
    ref: str | None
    amount: int
    reason: str


class Divert(Exception):
    """Raised by a precommit hook: the transaction took effect elsewhere.  The world rolls it
    back and the service continues as if it had committed."""


class GateReject(Exception):
    def __init__(self, violations: list[str]):
        super().__init__("; ".join(violations))
        self.violations = violations


class Gate(Protocol):
    def check(self, world: "World", ops: list[tuple]) -> list[str]:
        """Return violations of the post-state; empty admits the transaction.

        Optional hooks: ``bind(world)`` is called when the gate is attached;
        ``recheck(world) -> list[str]`` is called after an operator restore,
        and a non-empty result refuses the restore.
        """


def _summary(ch: Char) -> tuple[int, frozenset[str]]:
    return ch.gold, frozenset(ch.items)


class World:
    def __init__(self, shards: tuple[str, ...] = ("A", "B"), gate: Gate | None = None):
        self.shards: dict[str, dict[str, Char]] = {s: {} for s in shards}
        self.mail: dict[str, Mail] = {}
        self.auction: dict[str, Listing] = {}
        self.item_type: dict[str, str] = {}
        self.ledger: list[LedgerEntry] = []
        # honeytoken identifier -> the identifier it is a duplicate of (shadow world only)
        self.alias: dict[str, str] = {}
        # Id allocation.  Inside a request scope (set by the shadow router)
        # ids are "<kind><scope>.<n>", so replaying the same request in a
        # forked world allocates the same ids; outside a scope a global
        # sequence is used.
        self.scope: str | None = None
        # Shared clock (requests issued so far), set by the router in both worlds.
        self.now = 0
        # While set, a gate with ``repair`` may amend a violating transaction
        # instead of rejecting it (shadow-world deception; see deception.py).
        self.deceive = False
        self._seq = 0
        self._nread = 0  # reads of the stores made through the accessors below
        # with track_reads: the keys the running step has read, each with the value it had (reset by shadow.scoped)
        self.track_reads = False
        self._step_reads: list[tuple] = []
        self.carried: set[str] = set()  # scopes that read in a step they did not finish in (see shadow.scoped)
        self._scope_seq: dict[str, int] = {}
        self._txn: list[tuple[tuple, Callable[[], None]]] | None = None
        self._gate: Gate | None = None
        self.gate = gate
        self.on_commit: Callable[[str | None, list[tuple]], None] | None = None
        # Called with (scope, ops) after the gate admits a transaction and
        # before it commits; raising rolls the transaction back.
        self.precommit: Callable[[str | None, list[tuple]], None] | None = None
        # While a list, every committed transaction's undo entries and ops are
        # appended to it, so a whole request (several transactions) can be
        # undone with ``undo_journal`` (speculative execution in the shadow).
        self.journal: list | None = None
        self._txn_seq: tuple | None = None
        # Called with (scope, violations, calls) after the gate has refused a
        # transaction and it has been rolled back; ``calls`` are the mutator
        # calls the transaction made.  Returning True means the caller was
        # diverted (the transaction was admitted elsewhere), and the service
        # continues as if it had committed.
        self.on_reject: Callable[[str | None, list[str], list[tuple]], bool] | None = None
        self._calls: list[tuple] | None = None

    def begin_journal(self) -> None:
        self.journal = [(self._seq, dict(self._scope_seq))]

    def end_journal(self, undo: bool) -> list[tuple]:
        """Stop journalling; return the journalled ops, undoing them first if asked."""
        journal, self.journal = self.journal, None
        assert journal is not None
        (seq, scope_seq), entries = journal[0], journal[1:]
        ops = [op for op, _ in entries]
        if undo:
            for _, u in reversed(entries):
                u()
            self._seq, self._scope_seq = seq, scope_seq
            if entries and self._gate is not None and hasattr(self._gate, "recheck"):
                self._gate.recheck(self)  # rebuild the gate's incremental index
        return ops

    def alloc(self, kind: str) -> str:
        if self.scope is None:
            self._seq += 1
            return f"{kind}{self._seq}"
        n = self._scope_seq.get(self.scope, 0) + 1
        self._scope_seq[self.scope] = n
        return f"{kind}{self.scope}.{n}"

    def fork(self) -> "World":
        """An independent copy of every store (no gate attached)."""
        if self._txn is not None:
            raise RuntimeError("fork inside a transaction")
        w = World(tuple(self.shards))
        for name in STORES:
            setattr(w, name, copy.deepcopy(getattr(self, name)))
        w._seq, w._scope_seq = self._seq, dict(self._scope_seq)
        w.now = self.now
        return w

    @property
    def gate(self) -> Gate | None:
        return self._gate

    @gate.setter
    def gate(self, gate: Gate | None) -> None:
        if self._txn is not None:
            raise RuntimeError("cannot change the gate inside a transaction")
        self._gate = gate
        if gate is not None and hasattr(gate, "bind"):
            gate.bind(self)

    # ------------------------------------------------------------ transactions
    @contextmanager
    def txn(self) -> Iterator["World"]:
        if self._txn is not None:
            raise RuntimeError("nested transaction (a yield inside a txn?)")
        self._txn = []
        # id counters are part of the transaction: a rolled-back request must
        # not shift the ids its rerun (or a replay) allocates
        self._txn_seq = (self._seq, dict(self._scope_seq))
        self._calls = [] if self.on_reject is not None else None
        try:
            yield self
        except BaseException:
            self._rollback()
            raise
        ops = [op for op, _ in self._txn]
        # the gate's index absorbs the transaction only once it commits: a
        # precommit hook can still roll it back
        staged = hasattr(self.gate, "stage")
        check = self.gate.stage if staged else getattr(self.gate, "check", None)
        violations = check(self, ops) if self.gate and ops else []
        if violations and self.deceive and hasattr(self.gate, "repair"):
            try:
                repaired = self.gate.repair(self, violations)
            except BaseException:
                self._rollback()
                raise
            if repaired:
                ops = [op for op, _ in self._txn]
                violations = check(self, ops)
        if violations:
            calls, self._calls = self._calls, None
            self._rollback()
            if staged:
                self.gate.discard()
            if self.on_reject is not None and calls is not None and self.on_reject(self.scope, violations, calls):
                return
            raise GateReject(violations)
        if self.precommit is not None and ops:
            try:
                self.precommit(self.scope, ops)
            except Divert:
                self._calls = None
                self._rollback()
                if staged:
                    self.gate.discard()
                return
            except BaseException:
                self._calls = None
                self._rollback()
                if staged:
                    self.gate.discard()
                raise
        self._calls = None
        if staged and ops:
            self.gate.accept()
        if self.journal is not None:
            self.journal.extend(self._txn)
        self._txn = None
        if self.on_commit is not None and ops:
            self.on_commit(self.scope, ops)

    def _rollback(self) -> None:
        assert self._txn is not None
        for _, undo in reversed(self._txn):
            undo()
        self._txn = None
        if self._txn_seq is not None:
            self._seq, self._scope_seq = self._txn_seq[0], dict(self._txn_seq[1])

    def _log(self, op: tuple, undo: Callable[[], None]) -> None:
        if self._txn is None:
            raise RuntimeError(f"mutation outside a transaction: {op}")
        self._txn.append((op, undo))

    # ------------------------------------------------------------------- reads
    def peek(self, key: tuple):
        """The value a read recorded in ``_step_reads`` returns now, in a form that compares by
        content (not counted as a read)."""
        if key[0] == "locate":
            return next((s for s, chars in self.shards.items() if key[1] in chars), None)
        v = (self.shards[key[1]].get(key[2]) if key[0] == "char"
             else self.auction.get(key[1]) if key[0] == "listing" else self.mail.get(key[1]))
        if v is None:
            return None
        return tuple(sorted((k, tuple(sorted(x)) if isinstance(x, (set, frozenset)) else x)
                            for k, x in vars(v).items()))

    def char(self, shard: str, cid: str) -> Char | None:
        self._nread += 1
        if self.track_reads and not self._txn:  # before the step's own writes
            self._step_reads.append((("char", shard, cid), self.peek(("char", shard, cid))))
        return self.shards[shard].get(cid)

    def listing(self, lid: str) -> Listing | None:
        self._nread += 1
        if self.track_reads and not self._txn:  # before the step's own writes
            self._step_reads.append((("listing", lid), self.peek(("listing", lid))))
        return self.auction.get(lid)

    def mail_get(self, mid: str) -> Mail | None:
        self._nread += 1
        if self.track_reads and not self._txn:  # before the step's own writes
            self._step_reads.append((("mail", mid), self.peek(("mail", mid))))
        return self.mail.get(mid)

    def locate(self, cid: str) -> str | None:
        self._nread += 1
        if self.track_reads and not self._txn:  # before the step's own writes
            self._step_reads.append((("locate", cid), self.peek(("locate", cid))))
        for shard, chars in self.shards.items():
            if cid in chars:
                return shard
        return None

    # --------------------------------------------------------------- characters
    def put_char(self, shard: str, cid: str, ch: Char) -> None:
        prev = self.shards[shard].get(cid)
        new = ch.copy()
        self.shards[shard][cid] = new

        def undo() -> None:
            if prev is None:
                self.shards[shard].pop(cid, None)
            else:
                self.shards[shard][cid] = prev

        self._log(("put_char", shard, cid, prev and _summary(prev), _summary(new)), undo)

    def del_char(self, shard: str, cid: str) -> bool:
        prev = self.shards[shard].pop(cid, None)
        if prev is None:
            return False
        self._log(("del_char", shard, cid, _summary(prev)),
                  lambda: self.shards[shard].__setitem__(cid, prev))
        return True

    def set_gold(self, shard: str, cid: str, value: int) -> None:
        ch = self.shards[shard][cid]
        prev = ch.gold
        ch.gold = wrap_int32(value)
        self._log(("set_gold", shard, cid, prev, ch.gold), lambda: setattr(ch, "gold", prev))

    def add_item(self, shard: str, cid: str, iid: str) -> None:
        ch = self.shards[shard][cid]
        if iid in ch.items:
            return
        if self.alias:
            # a honeytoken that stands for a duplicate of an identifier behaves in a bag as that
            # identifier does on the unmonitored server, where a bag holds an identifier once
            root = self.alias.get(iid, iid)
            if any(self.alias.get(x, x) == root for x in ch.items):
                return
        ch.items.add(iid)
        self._log(("add_item", shard, cid, iid), lambda: ch.items.discard(iid))

    def remove_item(self, shard: str, cid: str, iid: str) -> bool:
        """DELETE ... WHERE id = iid; returns whether a row was affected."""
        ch = self.shards[shard].get(cid)
        if ch is None or iid not in ch.items:
            return False
        ch.items.discard(iid)
        self._log(("remove_item", shard, cid, iid), lambda: ch.items.add(iid))
        return True

    # --------------------------------------------------------- mail / auction
    def put_mail(self, mail: Mail) -> str:
        mid = self.alloc("m")
        self.mail[mid] = mail
        self._log(("put_mail", mid, mail.items, mail.gold, mail.to, mail.frm), lambda: self.mail.pop(mid, None))
        return mid

    def del_mail(self, mid: str) -> None:
        prev = self.mail.pop(mid)
        self._log(("del_mail", mid, prev.items, prev.gold, prev.to, prev.frm),
                  lambda: self.mail.__setitem__(mid, prev))

    def replace_mail_items(self, mid: str, items: tuple[str, ...]) -> None:
        m = self.mail[mid]
        old = m.items
        m.items = tuple(items)
        self._log(("replace_mail_items", mid, old, m.items), lambda: setattr(m, "items", old))

    def put_listing(self, listing: Listing) -> str:
        lid = self.alloc("l")
        self.auction[lid] = listing
        self._log(("put_listing", lid, listing.item, listing.state), lambda: self.auction.pop(lid, None))
        return lid

    def set_listing_state(self, lid: str, state: str) -> None:
        listing = self.auction[lid]
        prev = listing.state
        listing.state = state
        self._log(("set_listing_state", lid, prev, state, listing.item),
                  lambda: setattr(listing, "state", prev))

    def set_listing_item(self, lid: str, iid: str) -> None:
        listing = self.auction[lid]
        old = listing.item
        listing.item = iid
        self._log(("set_listing_item", lid, old, iid, listing.state), lambda: setattr(listing, "item", old))

    # ------------------------------------------------------- ledger (sources/sinks)
    def _append_ledger(self, entry: LedgerEntry) -> None:
        self.ledger.append(entry)
        self._log(("ledger",) + tuple(vars(entry).values()), self.ledger.pop)

    def mint_item(self, item_type: str, reason: str) -> str:
        iid = self.alloc("i")
        self.item_type[iid] = item_type
        self._log(("register_item", iid, item_type), lambda: self.item_type.pop(iid, None))
        self._append_ledger(LedgerEntry("mint_item", iid, 1, reason))
        return iid

    def set_alias(self, iid: str, of: str) -> None:
        """Record that ``iid`` stands for a duplicate of ``of`` (deceptive repair only)."""
        root = self.alias.get(of, of)
        self.alias[iid] = root
        self._log(("alias", iid, root), lambda: self.alias.pop(iid, None))

    def retag_ledger(self, pos: int, ref: str) -> None:
        """Point ledger entry ``pos`` at another item id (deceptive repair only)."""
        old = self.ledger[pos]
        self.ledger[pos] = LedgerEntry(old.kind, ref, old.amount, old.reason)
        self._log(("retag_ledger", pos, old.kind, old.ref, ref), lambda: self.ledger.__setitem__(pos, old))

    def sink_item(self, iid: str, reason: str) -> None:
        self._append_ledger(LedgerEntry("sink_item", iid, 1, reason))

    def mint_gold(self, amount: int, reason: str) -> None:
        self._append_ledger(LedgerEntry("mint_gold", None, amount, reason))

    def sink_gold(self, amount: int, reason: str) -> None:
        self._append_ledger(LedgerEntry("sink_gold", None, amount, reason))

    # ---------------------------------------------------- server snapshot/restore
    def snapshot(self) -> dict:
        if self._txn is not None:
            raise RuntimeError("snapshot inside a transaction")
        return {name: copy.deepcopy(getattr(self, name)) for name in STORES}

    def restore(self, snap: dict, stores: tuple[str, ...] = STORES) -> None:
        """Operator-level restore of the named stores (not a game transaction).

        A gate with ``recheck`` audits the restored state; if it finds
        violations the restore is undone and refused with GateReject.
        """
        if self._txn is not None:
            raise RuntimeError("restore inside a transaction")
        before = {name: getattr(self, name) for name in stores}
        for name in stores:
            setattr(self, name, copy.deepcopy(snap[name]))
        if self._gate is not None and hasattr(self._gate, "recheck"):
            violations = self._gate.recheck(self)
            if violations:
                for name, value in before.items():
                    setattr(self, name, value)
                self._gate.recheck(self)
                raise GateReject(violations)


# Mutators whose calls a transaction records (only while ``on_reject`` is set), so that a
# transaction the gate refused can be applied to a fork of the same pre-state.
_MUTATORS = ("put_char", "del_char", "set_gold", "add_item", "remove_item", "put_mail", "del_mail",
             "replace_mail_items", "put_listing", "set_listing_state", "set_listing_item", "mint_item",
             "retag_ledger", "sink_item", "mint_gold", "sink_gold", "set_alias")


def _recording(name: str):
    inner = getattr(World, name)

    def method(self, *args, **kw):
        if self._calls is not None:
            if name == "set_gold":
                # recorded as a change, as the service computes it from the balance at commit
                shard, cid, value = args
                self._calls.append(("add_gold", (shard, cid, value - self.shards[shard][cid].gold), {}))
            else:
                self._calls.append((name, copy.deepcopy(args), dict(kw)))
        return inner(self, *args, **kw)

    method.__name__, method.__doc__ = name, inner.__doc__
    return method


for _name in _MUTATORS:
    setattr(World, _name, _recording(_name))


def replay_calls(world: World, calls: list[tuple]) -> None:
    """Apply recorded mutator calls inside an open transaction of ``world``."""
    for name, args, kw in calls:
        if name == "add_gold":
            shard, cid, delta = args
            world.set_gold(shard, cid, world.shards[shard][cid].gold + delta)
        else:
            getattr(world, name)(*copy.deepcopy(args), **kw)
