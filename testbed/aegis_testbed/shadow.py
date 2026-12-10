"""Shadow world: divert flagged accounts into a Σ-valid fork of the real world.

Pipeline
  trigger   the real world's Σ-gate rejects an account's request; the
            rejection (named constraint) flags the account.
  closure   a policy picks the accounts that move with it (the shadow
            closure), from the in-game interaction graph at flag time.
  fork      the shadow world S is a copy of the real world R at that moment,
            with its own Σ-gate.
  route     requests of shadowed accounts run in S only.  Every other request
            runs in R and is then *mirrored* into S with the same request
            scope, so S keeps the rest of the world alive and allocates the
            same ids; a mirrored request whose outcome differs in S is a
            divergence.
  observe   an account sees only the world it is routed to.  Accounts in
            different worlds that compare notes out of band (a confederate
            outside the closure) can catch the split; accounts inside one
            world cannot, since that world is Σ-valid at every commit.

Mirrors run synchronously in the same scheduler step as the real commit, so
S applies real requests in R's commit order.  A request already in flight
when the fork happens is not mirrored (counted as ``fork_window``).
"""

from __future__ import annotations

import copy
import itertools
from collections import Counter
from typing import Any, Callable, Iterable

from .economy import Economy
from .deception import DeceptionGate
from .gate import SigmaGate
from .observe import board, mail_between, presence, profile
from .sched import Op, drive
from .world import INT32_MAX
from .world import STORES, Divert, Gate, GateReject, LedgerEntry, World, replay_calls

ClosurePolicy = Callable[["ShadowRouter", str], set[str]]

# Which positional args name a counterpart account (for the interaction graph).
_COUNTERPART = {"mail_send": (1, 2), "trade_simple": (1, 2)}


def scoped(world: World, scope: str, gen: Op, deceive: bool = False) -> Op:
    """Run ``gen`` with ``world.scope`` (and ``world.deceive``) set while it
    executes, not while it is suspended."""
    try:
        while True:
            world.scope, world.deceive = scope, deceive
            before = world._nread
            world._step_reads = []
            try:
                label = next(gen)
            except StopIteration as stop:
                return stop.value
            finally:
                world.scope, world.deceive = None, False
            if world._nread != before:
                world.carried.add(scope)  # the request holds a value it read in a step that suspended
            yield label
    finally:
        world.carried.discard(scope)


class CrossWorldConflict(Exception):
    """An R transaction touches state that S already holds differently: the
    request must run in S instead (commit-time recheck of Definition 9)."""


class _Raised:
    """A request's run in R ended with a service error; S decides what the caller receives."""

    def __init__(self, exc: Exception):
        self.exc = exc


def _ok(result: Any) -> bool:
    return result is not False and result is not None and not isinstance(result, _Raised)


def _reply(result: Any) -> Any:
    if isinstance(result, _Raised):
        raise result.exc
    return result


class ShadowRouter:
    def __init__(
        self,
        world: World,
        flaws: Iterable[str] = (),
        policy: ClosurePolicy | None = None,
        make_gate: Callable[[], Gate] = SigmaGate,
        make_shadow_gate: Callable[[], Gate] | None = None,
        deceive: bool = True,
        taint_hops: int | None = None,
        export: bool = False,
        migrate: bool = False,
        migrate_hops: int | None = None,
        control: bool = False,
        economy: Callable[..., Economy] = Economy,
        audit_mirror: bool = False,
        mirror_all: bool = True,
        recheck: bool = True,
        validate: bool = True,
        adopt: bool = True,
        admit_first: bool = True,
        sync_reroute: bool = True,
        dual: bool = True,
        twin: bool = True,
    ):
        """deceive: shadowed requests that violate Σ get a deceptive repair
        (DeceptionGate) instead of a rejection where one exists.

        taint_hops: if set, the closure also grows *dynamically*: an account
        that receives value (items or gold, by mail or trade) from a shadowed
        account at taint depth d < taint_hops joins S at depth d + 1 before
        the transfer runs (closure members chosen at flag time have depth 0).
        Value from depth == taint_hops is delivered in S only.

        export: readers in R see a shadowed account's π-facts (profile,
        location, its listings, mail to or from it) as they are in S.  R's
        state is untouched; only the view of shadowed accounts is exported.
        migrate: copy-on-write for worlds.  A request that would make one
        world write another world's account first moves the R-side party into
        S: a shadowed caller mailing, trading with, or buying from an R
        account moves that account; an R caller trading with a shadowed
        account or buying one of its S listings moves itself.  Mail *to* a
        shadowed account needs no move (it is mirrored into S).
        migrate_hops: no move beyond this depth (mail is then delivered in S
        only, and cross-world trades are refused).
        control: the null world of the distinguishing game.  The triggering
        request is rejected exactly as with a shadow, but then the gate goes
        blind and nobody is diverted, so the retry really succeeds in R."""
        self.R = world
        self.flaws = frozenset(flaws)
        self.economy = economy  # the domain's services (game economy by default)
        self.econ_R = economy(world, self.flaws)
        self.make_gate = make_gate
        self.deceive = deceive
        self.make_shadow_gate = make_shadow_gate or (DeceptionGate if deceive else make_gate)
        if world.gate is None:
            world.gate = make_gate()
        self.policy = policy or singleton
        self.S: World | None = None
        self.econ_S: Economy | None = None
        self.shadowed: set[str] = set()
        self.edges: Counter = Counter()  # frozenset({a, b}) -> interactions
        self.flags: list[tuple[str, list[str], set[str]]] = []
        self.stats: Counter = Counter()
        self._rids = itertools.count(1)
        self._epoch = 0
        self.taint_hops = taint_hops
        self.export = export
        self.migrate = migrate
        self.migrate_hops = migrate_hops
        self.control = control
        self.audit_mirror = audit_mirror
        # mirror_all=False: a frozen decoy (honey-patch style).  S receives
        # only traffic addressed to contained accounts, not the rest of the world.
        self.mirror_all = mirror_all  # check Lemma 21's invariant after every request
        self.mirror_violations: Counter = Counter()  # key kind -> requests after which it failed
        self.exploit_log: list[tuple[bool, ...]] = []  # outcomes the attacker saw (eval only)
        self.depth: dict[str, int] = {}
        self.joined_at: dict[str, int] = {}  # account -> shadow requests served when it joined
        self._active: set[str] = set()  # R requests executing now
        self.s_log: list[tuple[str, str, str, tuple, bool]] = []  # (rid, caller, method, args, ok) served in S
        self._window: dict[str, list[tuple]] = {}  # in-flight at fork -> ops committed after it
        self.recheck = recheck
        # validating: commit-time validation by execution (Definition 3).  An R
        # transaction commits only if executing the request in S produces the
        # same writes (deltas on contained and private keys); that execution is
        # the mirror.  Migration is decided by the writes S actually commits.
        # validate=False keeps the earlier design: start-time migration and a
        # pre-image recheck at commit, with the mirror re-executed afterwards
        self.validating = migrate and recheck and validate
        world.on_commit = self._on_commit
        world.precommit = (self._validate if self.validating else self._precommit) if recheck else None
        self._callers: dict[str, tuple] = {}  # rid -> (caller, method, args), for R requests in flight
        self._validated: dict[str, Any] = {}  # rid -> S outcome of an accepted validation
        self._conflict_depth: dict[str, int] = {}
        self._wrote: set[str] = set()  # R scopes that committed a write
        self._prefork: set[str] = set()  # R requests that wrote before the fork and were still in flight
        self._copy_after: set[str] = set()  # R requests outside (L1): later commits copied into S
        self._s_callers: dict[str, str] = {}  # S rid -> caller
        self._speculating = False
        # adopt: on a failed validation, keep the execution in S as the
        # request's run there instead of re-running it (no extra latency)
        self.adopt = adopt
        self._adopted: dict[str, Any] = {}
        self.dropped_by: Counter = Counter()
        self.outcomes: list | None = None  # (step, caller, method, ok) of every request, when recording
        self._pending: list[tuple[int, str, str, int]] = []  # (due, mid, recipient, depth): undelivered S mail
        self.banned: set[str] = set()  # flag closures sanctioned at an incident close
        self.caught: set[str] = set()  # contained accounts whose own request violated the invariants in S
        # admit_first: the transaction the gate refuses in R is not returned to the caller as a
        # failure.  R rolls it back, S forks from that pre-state, and the same transaction is
        # applied to S under the deceptive gate, so the flagged request succeeds in S.  The null
        # world (control) is then the unmonitored server: no gate, no failed attempt.
        self.admit_first = admit_first
        self.sync_reroute = sync_reroute
        # dual: a request served from S is also executed in R when it commits.  If it writes
        # the same there (values outside C and H, deltas inside) it commits in both worlds and
        # moves nobody; only a write that R cannot reproduce moves its owners (Definition 2).
        self.dual = dual
        self._s_req: dict[str, tuple] = {}  # S rid -> (method, args)
        # twin: a request of a caller outside C runs in both worlds in step.  Its run in S (the
        # twin) has the same suspension points as its run in R, so a service that acts on a
        # value it read before a suspension behaves in S as on one server.  A step commits in
        # R only if the twin's step commits the same writes; at the first step where the two
        # runs differ the caller moves and the twin continues alone as the request's run.
        self.twin = twin
        self._twins: dict[str, list | None] = {}  # rid -> ops the twin committed in the current step
        self._twin_committed: set[str] = set()  # rids whose R run committed in the current step
        self._inflight: set[str] = set()  # R requests that were in flight when S forked (no twin)
        self._inflight_stale: set[str] = set()
        self._adopt_rid: str | None = None  # the request whose execution in S is being adopted
        self._twin_reply: dict[str, Any] = {}  # rid -> what its execution in S returned
        self._dual: set[str] = set()  # S requests that also committed in R
        self._ry: dict[str, int] = {}  # rid -> suspension points its run in R has passed
        self._sy: dict[str, int] = {}  # rid -> suspension points of its execution in S
        self._diverted: set[str] = set()
        self.req_log: list | None = None  # (rid, caller, method, args, result) of every request, when recording
        if admit_first:
            if control:
                world.gate = None
            else:
                world.on_reject = self._admit

    # ----------------------------------------------------------------- views
    def world_of(self, cid: str) -> World:
        return self.S if cid in self.shadowed and self.S is not None else self.R

    def econ_of(self, cid: str) -> Economy:
        return self.econ_S if cid in self.shadowed and self.econ_S is not None else self.econ_R

    # --------------------------------------------------------------- trigger
    def flag(self, cid: str, reasons: list[str]) -> set[str]:
        closure = set(self.policy(self, cid)) | {cid}
        if self.S is None:
            self.fork()
        self.shadowed |= closure
        for c in closure:
            self.depth.setdefault(c, 0)
            self.joined_at.setdefault(c, self.stats["shadow_requests"])
        self.flags.append((cid, reasons, closure))
        self.stats["flags"] += 1
        return closure

    def _admit(self, scope: str | None, violations: list[str], calls: list[tuple]) -> bool:
        """R's gate refused the transaction of request ``scope`` and R rolled it back.  Flag the
        caller, fork S from this pre-state and apply the same transaction there under the
        deceptive gate.  A violation no repair can hide is refused in S too (GateReject)."""
        if scope not in self._callers:
            return False
        caller = self._callers[scope][0]
        if scope in self._twins or (caller in self.shadowed and scope not in self._inflight):
            raise CrossWorldConflict(("caller_moved", caller))
        self.flag(caller, violations)
        self._window.pop(scope, None)
        self._s_callers[scope] = caller
        self._s_req[scope] = self._callers[scope][1:]
        self._apply_in_S(scope, calls)
        self._diverted.add(scope)
        self.caught.add(caller)
        self.stats["admitted"] += 1
        self.stats["shadow_requests"] += 1
        return True

    def _apply_in_S(self, scope: str, calls: list[tuple]) -> None:
        """Apply to S, under the deceptive gate, the transaction a request computed in R."""
        S = self.S
        S.scope, S.deceive = scope, self.deceive
        try:
            with S.txn():
                replay_calls(S, calls)
        finally:
            S.scope, S.deceive = None, False

    def _precommit(self, scope: str | None, ops: list[tuple]) -> None:
        """Commit-time recheck (optimistic validation).  Definition 9 decides
        migration when a request starts; a shadowed account may change the
        same state in S while the request is suspended.  If the transaction's
        pre-images differ from S's current state, abort it: the caller then
        moves into S and the request runs there."""
        if not self.migrate or self.S is None or scope not in self._callers:
            return
        caller, method = self._callers[scope][:2]
        if caller in self.shadowed:
            # the caller migrated while this request was suspended: it now
            # lives in S, so the request must run there
            raise CrossWorldConflict(("caller_moved", caller))
        S = self.S
        private = getattr(self.econ_R, "is_private", lambda cid: False)
        inbound = method == "mail_send" or method in getattr(self.econ_R, "INBOUND_ONLY", ())
        for op in ops:
            kind = op[0]
            if kind in ("set_gold", "remove_item", "add_item") and private(op[2]):
                continue  # H keys may differ by design (Lemma 21 requires slack instead)
            if kind in ("set_gold", "add_item") and inbound and op[2] in self.shadowed:
                # a blind credit to a contained account: mirrored, outcome independent of its value,
                # unless the credit would cross a Sigma_pi bound (RANGE) in S, which R did not see
                if kind == "set_gold":
                    _, shard, cid, prev, new = op
                    ch = S.char(shard, cid)
                    if ch is None or not (0 <= ch.gold + (new - prev) <= INT32_MAX):
                        raise CrossWorldConflict(("inbound_range", cid))
                continue
            if kind == "set_gold":
                _, shard, cid, prev, _new = op
                ch = S.char(shard, cid)
                bad = ch is None or ch.gold != prev
            elif kind == "remove_item":
                _, shard, cid, iid = op
                ch = S.char(shard, cid)
                bad = ch is None or iid not in ch.items
            elif kind == "add_item":
                _, shard, cid, iid = op
                bad = S.char(shard, cid) is None
            elif kind == "set_listing_state":
                lid, prev = op[1], op[2]
                bad = lid not in S.auction or S.auction[lid].state != prev
            elif kind == "set_listing_item":
                lid, old = op[1], op[2]
                bad = lid not in S.auction or S.auction[lid].item != old
            elif kind in ("del_mail", "replace_mail_items"):
                bad = op[1] not in S.mail
            else:
                bad = False  # creations cannot conflict
            if bad:
                raise CrossWorldConflict(op)

    def _on_commit(self, scope: str | None, ops: list[tuple]) -> None:
        if scope is not None:
            self._wrote.add(scope)
        if scope in self._window:
            self._window[scope].extend(ops)
        if scope in self._copy_after and self.S is not None:
            self._copy_ops(ops)

    # ------------------------------------------- validation by execution (Def. 3)
    def _owners(self, world: World, op: tuple) -> list[str]:
        """Accounts whose pi-visible state an op writes."""
        kind = op[0]
        if kind in ("put_char", "del_char", "set_gold", "add_item", "remove_item"):
            out = [op[2]]
        elif kind in ("put_mail", "del_mail"):
            out = [op[4], op[5]]
        elif kind == "replace_mail_items":
            m = world.mail.get(op[1])
            out = [m.to, m.frm] if m is not None else []
        elif kind in ("put_listing", "set_listing_state", "set_listing_item"):
            listing = world.auction.get(op[1])
            out = [listing.seller] if listing is not None else []
        else:
            out = []
        # system senders (the auction house, admin) are not accounts
        return [o for o in out if self.R.locate(o) is not None or (self.S is not None and self.S.locate(o) is not None)]

    def _sig(self, ops: list[tuple]) -> Counter:
        """Effect signature: absolute values outside C and H, deltas on them."""
        private = getattr(self.econ_R, "is_private", lambda cid: False)
        out: Counter = Counter()
        for op in ops:
            if op[0] == "set_gold" and (op[2] in self.shadowed or private(op[2])):
                out[("dgold", op[1], op[2], op[4] - op[3])] += 1
            else:
                out[op] += 1
        return out

    def _speculate(self, rid: str, method: str, args: tuple) -> tuple[Any, list[tuple]]:
        """Execute a request in S with a journal left open (caller decides undo)."""
        S = self.S
        S.begin_journal()
        self._speculating = True
        gen, n = scoped(S, rid, getattr(self.econ_S, method)(*args)), 0
        try:
            while True:
                next(gen)
                n += 1
        except StopIteration as stop:
            res = stop.value
        except Exception as exc:
            res = _Raised(exc)
        finally:
            self._speculating = False
        self._sy[rid] = n
        return res, [op for op, _ in S.journal[1:]]

    def _join_depth(self, ops: list[tuple]) -> int:
        ds = [self.depth.get(o, 0) for op in ops for o in self._owners(self.R, op) if o in self.shadowed]
        return (min(ds) + 1) if ds else 1

    def _can_join(self, d: int) -> bool:
        return self.migrate_hops is None or d <= self.migrate_hops

    def _validate(self, scope: str | None, ops: list[tuple]) -> None:
        """Precommit hook of R (Definition 3, validation by execution)."""
        if self.S is None or scope not in self._callers:
            return
        caller, method, args = self._callers[scope]
        if scope in self._inflight_stale and scope not in self._prefork and scope not in self._validated \
                and self.R._calls is not None:
            # in flight when S forked: it has no twin, and what it read it read before the fork.
            # The transaction it computed is what one server would commit, so S applies it as it
            # stands.  R commits it too if it writes the same; otherwise R rolls back silently,
            # and the caller and the owners of what S wrote move.
            self.stats["inflight_carried"] += 1
            if any(v != self.S.peek(k) for k, v in self.R._step_reads):
                # the residual case: its last step read state on which the worlds differ
                self.stats["inflight_carried_diverged"] += 1
            self._s_callers[scope] = caller
            self._s_req[scope] = (method, args)
            self._twins[scope] = None  # capture what S commits
            try:
                self._apply_in_S(scope, list(self.R._calls))
                s_ops = self._twins[scope] or []
            finally:
                del self._twins[scope]
            if caller not in self.shadowed and self._sig(ops) == self._sig(s_ops):
                self._validated[scope] = True
                self.stats["mirrored"] += 1
                return
            if scope in getattr(self.S.gate, "repaired_scopes", ()) and caller not in self.shadowed:
                self.flag(caller, ["repaired in S"])
            self._adopt_rid = scope
            self._adopt_writes(caller, self._join_depth(s_ops), s_ops)
            self._diverted.add(scope)
            self.stats["commit_conflicts"] += 1
            self.stats["shadow_requests"] += 1
            raise Divert()
        if caller in self.shadowed:
            raise CrossWorldConflict(("caller_moved", caller))
        if scope in self._twins:
            if self._sig(ops) != self._sig(self._twins[scope] or []):
                raise CrossWorldConflict(("validation", method))
            self._twin_committed.add(scope)
            return
        if scope in self._validated or scope in self._prefork:
            # a second writing transaction of one request, or one that also
            # wrote before the fork: outside (L1); S copies R's values
            self.stats["nonatomic_commits"] += 1
            self._copy_after.add(scope)
            return
        s_res, s_ops = self._speculate(scope, method, args)
        if self._sig(ops) == self._sig(s_ops):
            self.S.end_journal(undo=False)
            self._validated[scope] = s_res
            self.stats["mirrored"] += 1
            return
        d = self._join_depth(ops)
        if not self._can_join(d):
            self.S.end_journal(undo=False)  # bounded migration: S keeps its own outcome
            self._validated[scope] = s_res
            self.stats["bounded_leak"] += 1
            return
        if self.adopt and not isinstance(s_res, _Raised):
            # the execution in S is a valid run of q at this point: keep it as
            # q's run in S instead of running q again later (no extra latency)
            self.S.end_journal(undo=False)
            self._adopted[scope] = s_res
            self._adopt_writes(caller, d, s_ops)
            self._conflict_depth[scope] = d
            raise CrossWorldConflict(("validation", method))
        self.S.end_journal(undo=True)
        self._conflict_depth[scope] = d
        raise CrossWorldConflict(("validation", method))

    def _adopt_writes(self, caller: str, d: int, s_ops: list[tuple]) -> None:
        """Copy-on-write for an adopted execution: the S writes it made move
        their owners (Definition 2), as a commit of a contained request does."""
        private = getattr(self.econ_R, "is_private", lambda cid: False)
        self.join(caller, d) if caller not in self.shadowed else None
        for op in s_ops:
            for o in self._owners(self.S, op):
                if o in self.shadowed or o == "admin" or private(o):
                    continue
                if self._can_join(d + 1):
                    self.join(o, d + 1)

    def _s_commit(self, scope: str | None, ops: list[tuple]) -> None:
        """Copy-on-write: an account outside C whose state S has just written
        moves into S (exactly the accounts of the write closure)."""
        if scope in self._twins:
            self._twins[scope] = (self._twins[scope] or []) + list(ops)
            return
        if self._speculating or not self.validating or scope not in self._s_callers:
            return
        private = getattr(self.econ_R, "is_private", lambda cid: False)
        if self.dual and scope in self._s_req and scope not in self._dual and self._commit_in_R(scope, ops):
            return
        d = self.depth.get(self._s_callers[scope], 0) + 1
        for op in ops:
            if op[0] == "put_mail":
                m = self.S.mail.get(op[1])
                if m is not None and m.due > self.S.now:
                    # undelivered mail is not yet pi-visible to its recipient:
                    # the recipient moves when the mail is delivered
                    self._pending.append((m.due, op[1], m.to, d))
                    continue
            for o in self._owners(self.S, op):
                if o in self.shadowed or o == "admin" or private(o):
                    continue
                if self._can_join(d):
                    self.join(o, d)
                else:
                    self.stats["bounded_leak"] += 1

    def _commit_in_R(self, scope: str, s_ops: list[tuple]) -> bool:
        """Execute in R the request that has just committed ``s_ops`` in S, through R's strict
        gate and without suspension.  Keep it when it writes the same; undo it otherwise."""
        method, args = self._s_req[scope]
        R = self.R
        hooks = (R.precommit, R.on_reject)
        R.precommit = R.on_reject = None
        R.begin_journal()
        try:
            res = drive(scoped(R, scope, getattr(self.econ_R, method)(*args)))
        except Exception:
            res = None
        finally:
            R.precommit, R.on_reject = hooks
        r_ops = [op for op, _ in R.journal[1:]]
        same = _ok(res) and self._sig(r_ops) == self._sig(s_ops)
        R.end_journal(undo=not same)
        if same:
            self._dual.add(scope)
            self.stats["dual_commits"] += 1
        return same

    def _copy_ops(self, ops: list[tuple]) -> None:
        R, S = self.R, self.S
        for op in ops:
            kind = op[0]
            if any(o in self.shadowed for o in self._owners(R, op)):
                continue
            if kind in ("put_char", "del_char", "set_gold", "add_item", "remove_item"):
                shard, cid = op[1], op[2]
                ch = R.char(shard, cid)
                if ch is None:
                    S.shards[shard].pop(cid, None)
                else:
                    S.shards[shard][cid] = copy.deepcopy(ch)
            elif kind in ("put_mail", "del_mail", "replace_mail_items"):
                mid = op[1]
                if mid in R.mail:
                    S.mail[mid] = copy.deepcopy(R.mail[mid])
                else:
                    S.mail.pop(mid, None)
            elif kind in ("put_listing", "set_listing_state", "set_listing_item"):
                lid = op[1]
                if lid in R.auction:
                    S.auction[lid] = copy.deepcopy(R.auction[lid])
                else:
                    S.auction.pop(lid, None)
            elif kind == "register_item":
                S.item_type[op[1]] = R.item_type[op[1]]
            elif kind == "ledger":
                S.ledger.append(LedgerEntry(*op[1:]))

    def _sync_window(self, rid: str) -> None:
        """Copy into S what an in-flight-at-fork request committed in R after
        the fork (S was copied before those commits).  Entities of shadowed
        accounts are not overwritten (counted as conflicts)."""
        R, S = self.R, self.S
        ops = self._window.pop(rid, [])
        chars = {op[2] for op in ops if op[0] in ("put_char", "del_char", "set_gold", "add_item", "remove_item")}
        if chars & self.shadowed:
            # All or nothing: half a request would break Σ in S.  S keeps its
            # fork-time (Σ-valid) state for this request; under migrate the
            # other parties move into S, where that state is now their truth.
            self.stats["fork_window_conflicts"] += 1
            if self.migrate:
                private = getattr(self.econ_R, "is_private", lambda cid: False)
                for c in sorted(chars - self.shadowed):
                    if not private(c):
                        self.join(c, 1)
            return
        # Undo log for exactly the keys this sync touches (not a full copy of S).
        undo: list = []
        _MISSING = object()

        def keep(store: dict, key) -> None:
            undo.append((store, key, copy.deepcopy(store[key]) if key in store else _MISSING))
        ledger_len = len(S.ledger)
        for op in ops:
            kind = op[0]
            if kind in ("put_char", "del_char", "set_gold", "add_item", "remove_item"):
                keep(S.shards[op[1]], op[2])
            elif kind in ("put_mail", "del_mail", "replace_mail_items"):
                keep(S.mail, op[1])
            elif kind in ("put_listing", "set_listing_state", "set_listing_item"):
                keep(S.auction, op[1])
            elif kind == "register_item":
                keep(S.item_type, op[1])
        for op in ops:
            kind = op[0]
            if kind in ("put_char", "del_char", "set_gold", "add_item", "remove_item"):
                shard, cid = op[1], op[2]
                ch = R.char(shard, cid)
                if ch is None:
                    S.shards[shard].pop(cid, None)
                else:
                    S.shards[shard][cid] = copy.deepcopy(ch)
            elif kind in ("put_mail", "del_mail", "replace_mail_items"):
                mid = op[1]
                if mid in R.mail:
                    S.mail[mid] = copy.deepcopy(R.mail[mid])
                else:
                    S.mail.pop(mid, None)
            elif kind in ("put_listing", "set_listing_state", "set_listing_item"):
                lid = op[1]
                if lid in R.auction:
                    S.auction[lid] = copy.deepcopy(R.auction[lid])
                else:
                    S.auction.pop(lid, None)
            elif kind == "register_item":
                S.item_type[op[1]] = R.item_type[op[1]]
            elif kind == "ledger":
                S.ledger.append(LedgerEntry(*op[1:]))
        if S.gate is not None and hasattr(S.gate, "recheck") and S.gate.recheck(S):
            # The request depended on one that was skipped: Σ fails in S, so
            # undo the copy and leave S at its last Σ-valid state.
            for store, key, val in reversed(undo):
                if val is _MISSING:
                    store.pop(key, None)
                else:
                    store[key] = val
            del S.ledger[ledger_len:]
            S.gate.recheck(S)
            self.stats["fork_window_conflicts"] += 1
            if self.migrate:
                private = getattr(self.econ_R, "is_private", lambda cid: False)
                for c in sorted(chars - self.shadowed):
                    if not private(c):
                        self.join(c, 1)
            return
        S._scope_seq[rid] = R._scope_seq.get(rid, 0)
        self.stats["fork_window_synced"] += 1

    def fork(self) -> None:
        """Create S from R now (also usable with nobody shadowed, for tests)."""
        if self.validating:
            # in-flight requests are validated at their commit like any other;
            # one that already wrote before the fork is outside (L1)
            self._window = {}
            self._prefork = {rid for rid in self._active if rid in self._wrote}
        else:
            self._window = {rid: [] for rid in self._active}
        self._inflight = set(self._active) if self.twin else set()
        # those among them that hold a value read before the fork: the transaction such a request
        # computes is applied to S as it stands.  The others read only in the step that commits,
        # so their execution in S at that step is their run in S.
        self._inflight_stale = {rid for rid in self._inflight if rid in self.R.carried}
        self.stats["inflight"] += len(self._inflight)
        self.R.track_reads = bool(self._inflight_stale)
        self.S = self.R.fork()
        self.econ_S = self.economy(self.S, self.flaws)
        if getattr(self.econ_R, "share_aggregates", False):
            self.econ_S.aggregate_world = self.R  # aggregates are computed over the real world's view
            self.econ_S.agg_replay = self.econ_R.__dict__.setdefault("agg_reads", {})
        self.S.gate = self.make_shadow_gate()
        self.S.on_commit = self._s_commit
        self._epoch += 1

    # --------------------------------------------------------------- requests
    def _record(self, caller: str, method: str, args: tuple) -> None:
        if method in _COUNTERPART:
            for i in _COUNTERPART[method]:
                other = args[i]
                if other != caller:
                    self.edges[frozenset((caller, other))] += 1
        elif method == "auction_buyout":
            listing = self.world_of(caller).auction.get(args[0])
            if listing is not None and listing.seller != caller:
                self.edges[frozenset((caller, listing.seller))] += 1

    def _transfers(self, caller: str, method: str, args: tuple) -> list[tuple[str, str]]:
        """(giver, receiver) pairs of a value-carrying request."""
        if hasattr(self.econ_R, "transfers"):
            tr = self.econ_R.transfers(caller, method, args)
            if tr is not None:
                return tr
        if method == "mail_send":
            _, frm, to, *rest = args
            items = rest[0] if rest else ()
            gold = rest[1] if len(rest) > 1 else 0
            return [(frm, to)] if (items or gold) and frm != to else []
        if method == "trade_simple":
            _, a, b, *rest = args
            a_items = rest[0] if rest else ()
            b_gold = rest[1] if len(rest) > 1 else 0
            out = []
            if a_items:
                out.append((a, b))
            if b_gold:
                out.append((b, a))
            return out
        return []

    def join(self, cid: str, depth: int) -> None:
        """Move a real-world account into S (S already mirrors its state)."""
        self.shadowed.add(cid)
        self.depth[cid] = depth
        self.joined_at[cid] = self.stats["shadow_requests"]
        self.stats["taint_joins"] += 1

    def _taint(self, caller: str, method: str, args: tuple) -> None:
        if self.taint_hops is None or self.S is None:
            return
        for giver, receiver in self._transfers(caller, method, args):
            if giver in self.shadowed and receiver not in self.shadowed:
                d = self.depth.get(giver, 0)
                if d < self.taint_hops:
                    self.join(receiver, d + 1)

    def _writes(self, caller: str, method: str, args: tuple) -> list[str]:
        """Accounts other than the caller whose state this request writes."""
        if hasattr(self.econ_R, "writes"):  # a domain declares its own counterparties
            ws = self.econ_R.writes(self, caller, method, args)
            if ws is not None:
                return ws
        if method == "mail_send":
            return [args[2]] if args[2] != caller else []
        if method == "trade_simple":
            return [a for a in (args[1], args[2]) if a != caller]
        if method == "auction_buyout":
            listing = self.world_of(caller).auction.get(args[0])
            if caller not in self.shadowed and self.S is not None and args[0] in self.S.auction:
                s_listing = self.S.auction[args[0]]
                if s_listing.seller in self.shadowed:
                    listing = s_listing
            return [listing.seller] if listing is not None and listing.seller != caller else []
        return []

    def _migrate(self, caller: str, method: str, args: tuple) -> None:
        if not self.migrate or self.S is None:
            return
        others = self._writes(caller, method, args)
        lim = self.migrate_hops
        private = getattr(self.econ_R, "is_private", lambda cid: False)
        if caller in self.shadowed:
            d = self.depth.get(caller, 0)
            for o in others:
                # a write to state that no other reader can observe (e.g. a
                # merchant's balance) needs no move: nothing can disagree
                if o not in self.shadowed and o != "admin" and not private(o) and (lim is None or d < lim):
                    self.join(o, d + 1)
            return
        hit = [o for o in others if o in self.shadowed]
        if not hit:
            return
        if method == "mail_send" or method in getattr(self.econ_R, "INBOUND_ONLY", ()):
            return  # mirrored into S; the shadowed recipient reads it there
        d = min(self.depth.get(o, 0) for o in hit)
        if lim is None or d < lim:
            self.join(caller, d + 1)

    def _crosses(self, caller: str, method: str, args: tuple) -> bool:
        """A synchronous two-party trade cannot span the two worlds."""
        if method != "trade_simple":
            return False
        partner = args[2] if args[1] == caller else args[1]
        return (caller in self.shadowed) != (partner in self.shadowed)

    def tick(self) -> None:
        """Advance the shared clock; deliver due S mail (Definition 2 at delivery)."""
        now = self.stats["requests"]
        self.R.now = now
        if self.S is not None:
            self.S.now = now
            due = [p for p in self._pending if p[0] <= now]
            if due:
                self._pending = [p for p in self._pending if p[0] > now]
                private = getattr(self.econ_R, "is_private", lambda cid: False)
                for _, mid, to, d in due:
                    if mid in self.S.mail and mid not in self.R.mail and to not in self.shadowed \
                            and not private(to) and self.R.locate(to) is not None:
                        if self._can_join(d):
                            self.join(to, d)
                        else:
                            self.stats["bounded_leak"] += 1

    def request(self, caller: str, method: str, *args) -> Op:
        rid = f"r{next(self._rids)}"
        self.stats["requests"] += 1
        self.tick()
        self._record(caller, method, args)
        self._taint(caller, method, args)
        if not self.validating:
            self._migrate(caller, method, args)
            if self._crosses(caller, method, args):
                self.stats["boundary_refusals"] += 1
                return False
        ok, res = False, None
        try:
            res = yield from self._route(rid, caller, method, args)
            ok = _ok(res)
            return res
        finally:
            if self.outcomes is not None:
                self.outcomes.append((self.stats["requests"], caller, method, ok))
            if self.req_log is not None:
                self.req_log.append((rid, caller, method, args, res))
            if self.audit_mirror and self.S is not None:
                diff = self.mirror_diff()
                for kind in {k[0] for k in diff}:
                    self.mirror_violations[kind] += 1
                self.stats["mirror_checks"] += 1

    def mirror_diff(self) -> set[tuple]:
        """Lemma 21's invariant: R and S agree on every key outside the
        shadowed accounts C and the private keys H.  Returns the keys where
        they disagree (empty when the invariant holds)."""
        R, S, C = self.R, self.S, self.shadowed
        private = getattr(self.econ_R, "is_private", lambda cid: False)
        out: set[tuple] = set()
        skip = lambda cid: cid in C or private(cid)
        for shard in set(R.shards) | set(S.shards):
            rs, ss = R.shards.get(shard, {}), S.shards.get(shard, {})
            for cid in set(rs) | set(ss):
                if skip(cid):
                    continue
                a, b = rs.get(cid), ss.get(cid)
                if (a is None) != (b is None) or (a is not None and (a.gold != b.gold or a.items != b.items)):
                    out.add(("account", cid))
        for lid in set(R.auction) | set(S.auction):
            a, b = R.auction.get(lid), S.auction.get(lid)
            seller = (a or b).seller
            if skip(seller):
                continue
            if (a is None) != (b is None) or (a is not None and (a.state, a.price, a.item) != (b.state, b.price, b.item)):
                out.add(("listing", lid))
        for mid in set(R.mail) | set(S.mail):
            a, b = R.mail.get(mid), S.mail.get(mid)
            m = a or b
            if skip(m.frm) or skip(m.to):
                continue
            if (a is None) != (b is None) or (a is not None and (a.items, a.gold) != (b.items, b.gold)):
                out.add(("mail", mid))
        return out

    def _route(self, rid: str, caller: str, method: str, args: tuple) -> Op:
        if caller in self.shadowed:
            self.stats["shadow_requests"] += 1
            self._s_callers[rid] = caller
            self._s_req[rid] = (method, args)
            try:
                res = yield from scoped(self.S, rid, getattr(self.econ_S, method)(*args), self.deceive)
            except GateReject:
                self.stats["shadow_triggers"] += 1  # still cheating inside S
                self.caught.add(caller)
                self.s_log.append((rid, caller, method, args, False))
                raise
            except Exception:
                self.s_log.append((rid, caller, method, args, False))
                raise
            self.s_log.append((rid, caller, method, args, _ok(res)))
            if rid in getattr(self.S.gate, "repaired_scopes", ()):
                self.caught.add(caller)  # its own request violated the invariants inside S
            return res
        if self.twin and self.validating and self.S is not None:
            return (yield from self._twin_route(rid, caller, method, args))
        epoch, had_s = self._epoch, self.S is not None
        self._active.add(rid)
        self._callers[rid] = (caller, method, args)
        try:
            result = yield from self._counted(rid, scoped(self.R, rid, getattr(self.econ_R, method)(*args)))
        except CrossWorldConflict:
            # R is rolled back; the caller moves into S and the request runs there
            self.stats["commit_conflicts"] += 1
            self._active.discard(rid)
            self._callers.pop(rid, None)
            if caller not in self.shadowed:
                self.join(caller, self._conflict_depth.pop(rid, 1))
            self._conflict_depth.pop(rid, None)
            if rid in self._adopted:
                res = self._adopted.pop(rid)
                self.stats["shadow_requests"] += 1
                self.s_log.append((rid, caller, method, args, _ok(res)))
                yield from self._pad(rid)
                return res
            if not self.validating:
                # the rerun is a new request in S: Definition 9 applies to it again
                self._migrate(caller, method, args)
                if self._crosses(caller, method, args):
                    self.stats["boundary_refusals"] += 1
                    return False
            return (yield from self._rerun(rid, caller, method, args))
        except GateReject as rej:
            if self.control:
                self.R.gate = None  # undetected: later exploits land for real
                self.stats["control_blind"] += 1
            elif caller not in self.shadowed:
                self.flag(caller, rej.violations)
            raise
        except Exception as exc:
            # a service error in R: with validation, the execution in S decides the reply
            if not self.validating or self.S is None:
                raise
            result = _Raised(exc)
        finally:
            self._active.discard(rid)
            self._callers.pop(rid, None)
            if rid in self._window and self.S is not None:
                self._sync_window(rid)
        if rid in self._diverted:
            # admitted in S (see _admit): the service's own outcome is the reply
            self._diverted.discard(rid)
            self.s_log.append((rid, caller, method, args, _ok(result)))
            return result
        if self.validating:
            return (yield from self._finish(rid, caller, method, args, result))
        self._mirror(rid, method, args, result, epoch, had_s, caller)
        return result

    def _twin_route(self, rid: str, caller: str, method: str, args: tuple) -> Op:
        """A request of a caller outside C, executed in R and in S in step (see ``twin``)."""
        R, S = self.R, self.S
        gR = scoped(R, rid, getattr(self.econ_R, method)(*args))
        gS = scoped(S, rid, getattr(self.econ_S, method)(*args), self.deceive)
        self._active.add(rid)
        self._callers[rid] = (caller, method, args)
        self._s_req[rid] = (method, args)
        s_label, s_done, s_val = None, False, None
        try:
            while caller not in self.shadowed:
                # one step of the twin; its commit stands whatever R does
                self._twins[rid] = None
                try:
                    s_label, s_done, s_val = next(gS), False, None
                except StopIteration as stop:
                    s_label, s_done, s_val = None, True, stop.value
                except Exception as exc:
                    s_label, s_done, s_val = None, True, _Raised(exc)
                s_ops = self._twins[rid] or []
                # the same step in R, admitted by the precommit hook only if it writes the same
                self._twin_committed.discard(rid)
                conflict = False
                try:
                    r_label, r_done, r_val = next(gR), False, None
                except StopIteration as stop:
                    r_label, r_done, r_val = None, True, stop.value
                except (CrossWorldConflict, GateReject):
                    r_label, r_done, r_val, conflict = None, True, None, True
                except Exception as exc:
                    r_label, r_done, r_val = None, True, _Raised(exc)
                if conflict or (s_ops and rid not in self._twin_committed) or s_done != r_done:
                    same = False
                elif not s_done:
                    same = s_label == r_label
                elif isinstance(s_val, _Raised) or isinstance(r_val, _Raised):
                    same = isinstance(s_val, _Raised) and isinstance(r_val, _Raised)
                else:
                    same = s_val == r_val
                if same and s_done:
                    self.stats["mirrored"] += 1
                    self._twin_reply[rid] = s_val
                    return _reply(s_val)
                if same:
                    yield s_label
                    continue
                # the runs differ: the caller moves and the twin's execution is the request's run
                gR.close()
                del self._twins[rid]
                if rid in getattr(S.gate, "repaired_scopes", ()):
                    self.flag(caller, ["repaired in S"])  # its own transaction broke the invariants
                    self.stats["admitted"] += 1
                self._adopt_rid = rid
                # what R committed with the same values needs no move
                kept = [] if rid in self._twin_committed else s_ops
                self._adopt_writes(caller, self._join_depth(kept), kept)
                break
            else:
                # the caller was moved while this request was suspended: R's run is dropped
                gR.close()
                s_label, s_done = None, False
            self.stats["commit_conflicts"] += 1
            self._twins.pop(rid, None)
            self._callers.pop(rid, None)  # the request no longer runs in R
            self._s_callers[rid] = caller
            self.stats["shadow_requests"] += 1
            if not s_done:
                try:
                    if s_label is not None:
                        yield s_label
                    s_val = yield from gS
                except GateReject:
                    self.stats["shadow_triggers"] += 1
                    self.caught.add(caller)
                    self.s_log.append((rid, caller, method, args, False))
                    raise
                except Exception:
                    self.s_log.append((rid, caller, method, args, False))
                    raise
            self.s_log.append((rid, caller, method, args, _ok(s_val)))
            if rid in getattr(S.gate, "repaired_scopes", ()):
                self.caught.add(caller)
            self._twin_reply[rid] = s_val
            return _reply(s_val)
        finally:
            self._active.discard(rid)
            self._callers.pop(rid, None)
            self._twins.pop(rid, None)
            self._twin_committed.discard(rid)

    def _rerun(self, rid: str, caller: str, method: str, args: tuple) -> Op:
        """Run in S a request that could not commit in R.  With ``sync_reroute`` the run has no
        suspension point, like the execution of Definition 3, so a reroute takes no extra
        scheduler step."""
        if not self.sync_reroute:
            return (yield from self._route(rid, caller, method, args))
        # the request has already passed some suspension points in R: its run in S passes
        # those without suspending and suspends at the remaining ones, so it commits at the
        # scheduler step at which it would have committed had it started in S
        gen, skip = self._route(rid, caller, method, args), self._ry.pop(rid, 0)
        while True:
            try:
                label = next(gen)
            except StopIteration as stop:
                return stop.value
            if skip > 0:
                skip -= 1
                continue
            yield label

    def _pad(self, rid: str) -> Op:
        """Constant-time routing in the simulator: a request served from S after it started in R
        passes as many suspension points in total as its execution in S has."""
        if self.sync_reroute:
            for _ in range(self._sy.pop(rid, 0) - self._ry.pop(rid, 0)):
                yield "route:pad"

    def _counted(self, rid: str, gen: Op) -> Op:
        n = 0
        while True:
            try:
                label = next(gen)
            except StopIteration as stop:
                return stop.value
            n += 1
            self._ry[rid] = n
            yield label

    def _finish(self, rid: str, caller: str, method: str, args: tuple, result: Any) -> Op:
        """End of an R request under validation: compare the outcome with the
        accepted S execution, or validate a request that wrote nothing."""
        self._prefork.discard(rid)
        self._copy_after.discard(rid)
        if rid in self._validated:
            if _ok(self._validated.pop(rid)) != _ok(result):
                self.stats["outcome_divergences"] += 1
            return _reply(result)
        if self.S is None or rid in self._wrote:
            return _reply(result)  # wrote only before the fork: S holds it by the copy
        moved = caller in self.shadowed
        if moved and not (self.twin and rid in self._inflight):
            # migrated while suspended; R did nothing, so the request runs in S
            self.stats["commit_conflicts"] += 1
            return (yield from self._rerun(rid, caller, method, args))
        s_res, s_ops = self._speculate(rid, method, args)
        same = _ok(s_res) == _ok(result)  # both fail or both succeed without a write: R's reply stands
        if not s_ops and same:
            self.S.end_journal(undo=True)
            return _reply(result)
        if moved:
            self.S.end_journal(undo=True)
            self.stats["commit_conflicts"] += 1
            return (yield from self._rerun(rid, caller, method, args))
        if not self._can_join(1):
            self.S.end_journal(undo=True)
            self.stats["bounded_leak"] += 1
            return _reply(result)
        self.stats["commit_conflicts"] += 1
        if self.adopt and not isinstance(s_res, _Raised) and not self.sync_reroute:
            self.S.end_journal(undo=False)
            self._adopt_writes(caller, self._join_depth(s_ops), s_ops)
            self.stats["shadow_requests"] += 1
            self.s_log.append((rid, caller, method, args, _ok(s_res)))
            yield from self._pad(rid)
            return s_res
        self.S.end_journal(undo=True)
        self.join(caller, 1)
        return (yield from self._rerun(rid, caller, method, args))

    def call(self, caller: str, method: str, *args) -> Any:
        """A synchronous (non-generator) service call, e.g. create_char."""
        return drive(self._sync(caller, method, args))

    def _sync(self, caller: str, method: str, args: tuple) -> Op:
        rid = f"r{next(self._rids)}"
        target = self.econ_of(caller)
        world = target.w
        if self.req_log is not None:
            self.req_log.append((rid, caller, method, args, "sync"))
        world.scope = rid
        try:
            result = getattr(target, method)(*args)
        finally:
            world.scope = None
        if target is self.econ_R and self.S is not None:
            self.S.scope = rid
            try:
                getattr(self.econ_S, method)(*args)
            finally:
                self.S.scope = None
        return result
        yield  # pragma: no cover  (makes this a generator for drive)

    def _mirror(self, rid: str, method: str, args: tuple, result: Any, epoch: int, had_s: bool,
                caller: str | None = None) -> None:
        if self.S is None:
            return
        if not self.mirror_all and not (set(self._writes(caller, method, args)) & self.shadowed):
            self.stats["not_mirrored"] += 1
            return
        if not had_s or epoch != self._epoch:
            self.stats["fork_window"] += 1
            return
        self.stats["mirrored"] += 1
        try:
            s_result = drive(scoped(self.S, rid, getattr(self.econ_S, method)(*args)))
        except Exception:
            s_result = None
        if _ok(s_result) != _ok(result):
            self.stats["divergences"] += 1


    # ------------------------------------------------------------ merge-back
    def merge_back(self, accounts: Iterable[str]) -> dict:
        """End of incident: replay, into R and in S's order, every request the
        given (migrated, innocent) accounts made in S, under the same request
        scope so ids match.  R's strict Σ-gate decides each replay; requests
        that consumed shadow-only value (honeytokens, mail from a shadowed
        account) fail, everything else lands.  The accounts then return to R."""
        accounts = set(accounts)
        out = Counter()
        for rid, caller, method, args, ok in self.s_log:
            if caller not in accounts or not ok:
                continue
            out["attempted"] += 1
            if rid in self._dual:  # already committed in R when it ran
                out["merged"] += 1
                continue
            try:
                res = drive(scoped(self.R, rid, getattr(self.econ_R, method)(*args)))
            except Exception:
                res = None
            out["merged" if _ok(res) else "dropped"] += 1
            if not _ok(res):
                self.dropped_by[caller] += 1
        self.shadowed -= accounts
        self.stats["merged_back"] += len(accounts)
        return dict(out)

    def close_incident(self) -> dict:
        """Close the incident at a quiescent point (no request in flight):
        merge back every account that joined by migration, sanction the flag
        closure and any account whose own request violated the invariants
        inside S, and discard S.  The next flag forks a fresh S from R, so the
        migration closure restarts from the flagged accounts alone."""
        assert not self._active, "close_incident needs a quiescent router"
        if self.S is None:
            return {"moved": set(), "banned": set()}
        moved = {c for c in self.shadowed if self.depth.get(c, 0) >= 1 and c not in self.caught and "-mule" not in c}
        out = self.merge_back(moved)
        banned = {c for c in self.shadowed if "-mule" not in c}
        self.banned |= banned
        self.S = self.econ_S = None
        self.shadowed, self.caught = set(), set()
        self.depth, self.joined_at = {}, {}
        self.s_log, self._pending = [], []
        self._window, self._prefork, self._copy_after = {}, set(), set()
        self._validated, self._adopted, self._conflict_depth, self._s_callers = {}, {}, {}, {}
        self.stats["incidents_closed"] += 1
        return {**out, "moved": moved, "banned": banned}


# ---------------------------------------------------------------- closures
def singleton(router: ShadowRouter, cid: str) -> set[str]:
    return {cid}


def interaction_closure(min_weight: int) -> ClosurePolicy:
    """Connected component of the flagged account over edges with >= min_weight interactions."""

    def policy(router: ShadowRouter, cid: str) -> set[str]:
        adj: dict[str, set[str]] = {}
        for pair, n in router.edges.items():
            if n >= min_weight and len(pair) == 2:
                a, b = tuple(pair)
                adj.setdefault(a, set()).add(b)
                adj.setdefault(b, set()).add(a)
        seen, stack = {cid}, [cid]
        while stack:
            for nxt in adj.get(stack.pop(), ()):
                if nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
        return seen

    policy.__name__ = f"interaction>={min_weight}"
    return policy


def affinity_closure(tau: float) -> ClosurePolicy:
    """Component over *mutual-affinity* edges: a and b are linked when each
    sends at least a fraction tau of its interactions to the other.  Unlike
    raw counts this does not grow with activity, so busy honest players are
    not pulled in just for being busy."""

    def policy(router: ShadowRouter, cid: str) -> set[str]:
        total: Counter = Counter()
        for pair, n in router.edges.items():
            for a in pair:
                total[a] += n
        adj: dict[str, set[str]] = {}
        for pair, n in router.edges.items():
            if len(pair) != 2:
                continue
            a, b = tuple(pair)
            if n / total[a] >= tau and n / total[b] >= tau:
                adj.setdefault(a, set()).add(b)
                adj.setdefault(b, set()).add(a)
        seen, stack = {cid}, [cid]
        while stack:
            for nxt in adj.get(stack.pop(), ()):
                if nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
        return seen

    policy.__name__ = f"affinity>={tau}"
    return policy


def fixed_closure(members: Iterable[str]) -> ClosurePolicy:
    members = set(members)

    def policy(router: ShadowRouter, cid: str) -> set[str]:
        return members | {cid}

    policy.__name__ = "oracle"
    return policy


# --------------------------------------------------------------- observation
# What a reader sees.  Without export a reader sees its own world.  With
# export, a reader in R sees every shadowed account's π-facts as in S.

def _exported(router: ShadowRouter, reader: str) -> bool:
    return router.export and router.S is not None and reader not in router.shadowed


def v_profile(router: ShadowRouter, reader: str, target: str):
    if _exported(router, reader) and target in router.shadowed:
        return profile(router.S, target)
    return profile(router.world_of(reader), target)


def v_board(router: ShadowRouter, reader: str) -> tuple:
    w = router.world_of(reader)
    if not _exported(router, reader):
        return board(w)
    sh = router.shadowed
    return tuple(sorted([x for x in board(w) if x[0] not in sh] + [x for x in board(router.S) if x[0] in sh]))


def v_presence(router: ShadowRouter, reader: str) -> tuple:
    w = router.world_of(reader)
    if not _exported(router, reader):
        return presence(w)
    shards: dict[str, set] = {}
    for src, keep in ((w, lambda c: c not in router.shadowed), (router.S, lambda c: c in router.shadowed)):
        for sname, chars in src.shards.items():
            shards.setdefault(sname, set()).update(c for c in chars if keep(c))
    return tuple((sn, tuple(sorted(cs))) for sn, cs in sorted(shards.items()))


def v_mail(router: ShadowRouter, reader: str, frm: str, to: str) -> tuple:
    if _exported(router, reader) and (frm in router.shadowed or to in router.shadowed):
        return mail_between(router.S, frm, to)
    return mail_between(router.world_of(reader), frm, to)


def compare_out_of_band(router: ShadowRouter, a: str, b: str) -> list[str]:
    """Channels on which two accounts comparing notes see different worlds."""
    if router.world_of(a) is router.world_of(b) and not router.export:
        return []
    found = []
    if v_profile(router, a, a) != v_profile(router, b, a) or v_profile(router, a, b) != v_profile(router, b, b):
        found.append("profile")
    if v_board(router, a) != v_board(router, b):
        found.append("board")
    if v_presence(router, a) != v_presence(router, b):
        found.append("presence")
    if v_mail(router, a, a, b) != v_mail(router, b, a, b) or v_mail(router, a, b, a) != v_mail(router, b, b, a):
        found.append("mail")
    return sorted(set(found))
