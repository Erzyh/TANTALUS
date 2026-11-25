"""Σ-gate: admits a transaction only if its post-state satisfies Σ.

The gate knows the economy's constraints, not its services: it reads the
transaction's op log (and, in full mode, the stored state) and never which
service or which flaw produced it.  It is written independently of the
oracle -- a test checks neither module imports the other -- so the oracle
scores the gate rather than agreeing with itself.

Σ over the facts holds(L, i), minted(i), sunk(i), gold(L, g), on(s, c):

  item_single_location  holds(L1,i) ∧ holds(L2,i) → L1 = L2            (EGD)
  item_provenance       holds(L,i) → minted(i)                         (inclusion)
  no_resurrection       ⊥ ← holds(L,i) ∧ sunk(i)                       (denial)
  no_vanish             minted(i) ∧ ¬sunk(i) → ∃L holds(L,i)           (TGD)
  mint_once, sink_once  minted(i) / sunk(i) recorded at most once      (EGD on the ledger)
  balance_range         ⊥ ← gold(L,g) ∧ (g < 0 ∨ g > 2^31-1)           (denial)
  char_single_shard     on(s1,c) ∧ on(s2,c) → s1 = s2                  (EGD)
  gold_conservation     Σ_L gold(L) = Σ minted gold − Σ sunk gold      (aggregate)
  legit_source          ⊥ ← mint(x, reason) ∧ reason ∉ LEGIT_SOURCES   (hidden: reads the ledger only)

Every constraint but ``legit_source`` reads facts a player can observe
(item types, gold, presence; see observe.py).  ``legit_source`` reads only
the ledger, which no player sees; the shadow world relaxes exactly this one
(``allow_hidden=True``) so that deceptive repairs can mint honeytokens.

Incremental mode keeps a materialized index of these facts and checks only
the keys a transaction touches, plus the running gold totals, so the cost of
one check depends on the size of the delta, not of the world.  Full mode
rescans the world on every transaction; it is the reference for differential
testing and the baseline for the locality benchmark.
"""

from __future__ import annotations

import time
from collections import Counter, defaultdict
from dataclasses import dataclass, field

from .world import INT32_MAX, World

SIGMA = (
    "item_single_location", "item_provenance", "no_resurrection", "no_vanish",
    "mint_once", "sink_once", "balance_range", "char_single_shard", "gold_conservation",
    "legit_source",
)
HIDDEN = frozenset({"legit_source"})
LEGIT_SOURCES = frozenset({"grant", "vendor"})


def _char_loc(shard: str, cid: str) -> str:
    return f"char:{shard}/{cid}"


@dataclass
class _Facts:
    """Materialized facts, or (as a delta) signed changes to them."""
    locs: dict[str, Counter] = field(default_factory=lambda: defaultdict(Counter))
    minted: Counter = field(default_factory=Counter)
    sunk: Counter = field(default_factory=Counter)
    held_gold: int = 0
    ledger_gold: int = 0
    shards: dict[str, Counter] = field(default_factory=lambda: defaultdict(Counter))
    balances: dict[str, int] = field(default_factory=dict)  # delta: last written value
    illegit: int = 0  # mints whose reason is not a legitimate source

    @classmethod
    def scan(cls, world: World) -> "_Facts":
        f = cls()
        for shard, chars in world.shards.items():
            for cid, ch in chars.items():
                loc = _char_loc(shard, cid)
                f.shards[cid][shard] += 1
                f.held_gold += ch.gold
                f.balances[loc] = ch.gold
                for i in ch.items:
                    f.locs[i][loc] += 1
        for mid, m in world.mail.items():
            loc = f"mail:{mid}"
            f.held_gold += m.gold
            f.balances[loc] = m.gold
            for i in m.items:
                f.locs[i][loc] += 1
        for lid, l in world.auction.items():
            if l.state == "active":
                f.locs[l.item][f"auction:{lid}"] += 1
        for e in world.ledger:
            if e.kind in ("mint_item", "mint_gold") and e.reason not in LEGIT_SOURCES:
                f.illegit += 1
            if e.kind == "mint_item":
                f.minted[e.ref] += 1
            elif e.kind == "sink_item":
                f.sunk[e.ref] += 1
            elif e.kind == "mint_gold":
                f.ledger_gold += e.amount
            elif e.kind == "sink_gold":
                f.ledger_gold -= e.amount
        return f

    def absorb(self, op: tuple) -> None:
        """Add one logged op's effect to this delta."""
        kind = op[0]
        if kind == "put_char":
            _, shard, cid, prev, new = op
            loc = _char_loc(shard, cid)
            if prev is not None:
                self._char(cid, shard, loc, prev, -1)
            self._char(cid, shard, loc, new, +1)
            self.balances[loc] = new[0]
        elif kind == "del_char":
            _, shard, cid, prev = op
            self._char(cid, shard, _char_loc(shard, cid), prev, -1)
        elif kind == "set_gold":
            _, shard, cid, prev, new = op
            self.held_gold += new - prev
            self.balances[_char_loc(shard, cid)] = new
        elif kind in ("add_item", "remove_item"):
            _, shard, cid, iid = op
            self.locs[iid][_char_loc(shard, cid)] += 1 if kind == "add_item" else -1
        elif kind in ("put_mail", "del_mail"):
            _, mid, items, gold = op[:4]
            sign = 1 if kind == "put_mail" else -1
            loc = f"mail:{mid}"
            self.held_gold += sign * gold
            if sign > 0:
                self.balances[loc] = gold
            for i in items:
                self.locs[i][loc] += sign
        elif kind == "put_listing":
            _, lid, item, state = op
            if state == "active":
                self.locs[item][f"auction:{lid}"] += 1
        elif kind == "set_listing_state":
            _, lid, prev, state, item = op
            self.locs[item][f"auction:{lid}"] += (state == "active") - (prev == "active")
        elif kind == "replace_mail_items":
            _, mid, old, new = op
            for i in old:
                self.locs[i][f"mail:{mid}"] -= 1
            for i in new:
                self.locs[i][f"mail:{mid}"] += 1
        elif kind == "set_listing_item":
            _, lid, old, new, state = op
            if state == "active":
                self.locs[old][f"auction:{lid}"] -= 1
                self.locs[new][f"auction:{lid}"] += 1
        elif kind == "retag_ledger":
            _, _pos, lk, old, new = op
            target = self.minted if lk == "mint_item" else self.sunk if lk == "sink_item" else None
            if target is not None:
                target[old] -= 1
                target[new] += 1
        elif kind == "ledger":
            _, lk, ref, amount, reason = op
            if lk in ("mint_item", "mint_gold") and reason not in LEGIT_SOURCES:
                self.illegit += 1
            if lk == "mint_item":
                self.minted[ref] += 1
            elif lk == "sink_item":
                self.sunk[ref] += 1
            elif lk == "mint_gold":
                self.ledger_gold += amount
            elif lk == "sink_gold":
                self.ledger_gold -= amount
        # register_item: registry bookkeeping only, carries no Σ fact

    def _char(self, cid, shard, loc, summary, sign) -> None:
        gold, items = summary
        self.shards[cid][shard] += sign
        self.held_gold += sign * gold
        for i in items:
            self.locs[i][loc] += sign

    def merge(self, d: "_Facts") -> None:
        for i, cs in d.locs.items():
            tgt = self.locs[i]
            for loc, c in cs.items():
                tgt[loc] += c
                if tgt[loc] == 0:
                    del tgt[loc]
            if not tgt:
                del self.locs[i]
        for cid, cs in d.shards.items():
            tgt = self.shards[cid]
            for s, c in cs.items():
                tgt[s] += c
                if tgt[s] == 0:
                    del tgt[s]
            if not tgt:
                del self.shards[cid]
        self.minted.update(d.minted)
        self.sunk.update(d.sunk)
        self.held_gold += d.held_gold
        self.ledger_gold += d.ledger_gold
        self.illegit += d.illegit


def _merged(base: Counter | None, delta: Counter | None) -> list[str]:
    m = Counter(base or {})
    for k, c in (delta or {}).items():
        m[k] += c
    return sorted(k for k, c in m.items() if c > 0)


def _violations(ix: _Facts, d: _Facts | None, allow_hidden: bool = False) -> list[str]:
    """Σ-violations of ix (+ d).  With d, only keys d touches are checked."""
    out: list[str] = []
    dz = d or _Facts()
    items = (set(dz.locs) | set(dz.minted) | set(dz.sunk)) if d else \
        (set(ix.locs) | set(ix.minted) | set(ix.sunk))
    for i in sorted(items):
        held = _merged(ix.locs.get(i), dz.locs.get(i))
        minted = ix.minted.get(i, 0) + dz.minted.get(i, 0)
        sunk = ix.sunk.get(i, 0) + dz.sunk.get(i, 0)
        if len(held) > 1:
            out.append(f"item_single_location: {i} at {', '.join(held)}")
        if held and not minted:
            out.append(f"item_provenance: {i} never minted")
        if held and sunk:
            out.append(f"no_resurrection: {i} sunk but held")
        if minted and not sunk and not held:
            out.append(f"no_vanish: {i} held nowhere")
        if minted > 1:
            out.append(f"mint_once: {i} minted {minted}x")
        if sunk > 1:
            out.append(f"sink_once: {i} sunk {sunk}x")
    for loc, g in sorted((dz.balances if d else ix.balances).items()):
        if not 0 <= g <= INT32_MAX:
            out.append(f"balance_range: {loc} = {g}")
    for cid in sorted(dz.shards if d else ix.shards):
        shards = _merged(ix.shards.get(cid), dz.shards.get(cid))
        if len(shards) > 1:
            out.append(f"char_single_shard: {cid} on {', '.join(shards)}")
    held, ledger = ix.held_gold + dz.held_gold, ix.ledger_gold + dz.ledger_gold
    if held != ledger:
        out.append(f"gold_conservation: held {held} vs ledger {ledger}")
    illegit = dz.illegit if d else ix.illegit
    if illegit and not allow_hidden:
        out.append(f"legit_source: {illegit} mint(s) from a non-legitimate source")
    return out


class SigmaGate:
    def __init__(self, incremental: bool = True, allow_hidden: bool = False):
        self.incremental = incremental
        self.allow_hidden = allow_hidden
        self.ix = _Facts()
        self._staged = None
        self.stats: Counter = Counter()
        self.check_ns = 0

    def bind(self, world: World) -> None:
        self.ix = _Facts.scan(world)

    def recheck(self, world: World) -> list[str]:
        self.ix = _Facts.scan(world)
        v = _violations(self.ix, None, self.allow_hidden)
        self._count(v, "restores")
        return v

    def check(self, world: World, ops: list[tuple]) -> list[str]:
        """Check a transaction that commits exactly when this returns []."""
        v = self.stage(world, ops)
        self.accept()
        return v

    def stage(self, world: World, ops: list[tuple]) -> list[str]:
        """Check a transaction whose commit can still be refused (a precommit
        hook): the index absorbs it only at ``accept``."""
        t0 = time.perf_counter_ns()
        self._staged = None
        if self.incremental:
            d = _Facts()
            for op in ops:
                d.absorb(op)
            v = _violations(self.ix, d, self.allow_hidden)
            if not v:
                self._staged = ("delta", d)
        else:
            ix = _Facts.scan(world)
            v = _violations(ix, None, self.allow_hidden)
            if not v:
                self._staged = ("index", ix)
        self.check_ns += time.perf_counter_ns() - t0
        self._count(v, "checks")
        return v

    def accept(self) -> None:
        staged, self._staged = self._staged, None
        if staged is not None:
            if staged[0] == "delta":
                self.ix.merge(staged[1])
            else:
                self.ix = staged[1]

    def discard(self) -> None:
        self._staged = None

    def _count(self, v: list[str], what: str) -> None:
        self.stats[what] += 1
        if v:
            self.stats["rejects"] += 1
            for msg in v:
                self.stats["reject:" + msg.split(":", 1)[0]] += 1

    @property
    def rejects(self) -> int:
        return self.stats["rejects"]
