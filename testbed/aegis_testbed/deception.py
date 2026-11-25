"""Deceptive repair: let a shadowed exploit appear to succeed, Σ-validly.

When a shadowed account's transaction violates Σ, the shadow world's gate
does not reject it outright.  It first tries to *repair* the post-state using
only facts no player can observe -- item/row ids and the ledger -- so that
the repaired state satisfies every observable constraint and looks, through
the projection π (observe.py), exactly like the state the exploit would have
produced on an unguarded server:

  duplicate id at extra locations  -> each extra copy becomes a fresh
                                      honeytoken id of the same type
  id sunk twice                    -> the extra sink is retagged to a fresh
                                      honeytoken id (minted and sunk)
  sunk id still held               -> the held copy becomes a honeytoken
  minted id held nowhere           -> sink it (reason "honeytoken")
  gold held != ledger              -> mint/sink the difference ("honeytoken")

Honeytoken mints violate only ``legit_source``, the hidden constraint the
shadow gate relaxes.  If any *observable* constraint would remain violated
(a balance out of range, a character on two shards), no repair can hide it:
the transaction is rejected, exactly as in the real world.
"""

from __future__ import annotations

from .gate import HIDDEN, SigmaGate, _Facts, _merged
from .world import World

REPAIRABLE = frozenset({
    "item_single_location", "no_resurrection", "no_vanish", "sink_once", "gold_conservation",
})
HONEYTOKEN = "honeytoken"


class DeceptionGate(SigmaGate):
    """Σ-gate for the shadow world: relaxes hidden constraints and repairs."""

    def __init__(self):
        # repair reads the pre-state index, which only the incremental mode keeps
        super().__init__(incremental=True, allow_hidden=True)
        self.repaired_scopes: set = set()

    def repair(self, world: World, violations: list[str]) -> bool:
        names = {v.split(":", 1)[0] for v in violations}
        if not names <= REPAIRABLE | HIDDEN:
            self.stats["repair_refused"] += 1
            return False
        ops = [op for op, _ in world._txn]
        d = _Facts()
        for op in ops:
            d.absorb(op)
        base = self.ix  # pre-state: the failed check did not merge
        # the failed check was counted as a reject; re-file it as a repair
        self.stats["rejects"] -= 1
        for name in names:
            self.stats["reject:" + name] -= 1
            self.stats["repaired:" + name] += 1
        touched = set(d.locs) | set(d.minted) | set(d.sunk)
        for i in sorted(touched):
            self._repair_item(world, base, d, i)
        # gold: recompute after item repairs (they do not move gold)
        d2 = _Facts()
        for op, _ in world._txn:
            d2.absorb(op)
        diff = (base.held_gold + d2.held_gold) - (base.ledger_gold + d2.ledger_gold)
        if diff > 0:
            world.mint_gold(diff, HONEYTOKEN)
        elif diff < 0:
            world.sink_gold(-diff, HONEYTOKEN)
        self.stats["repairs"] += 1
        self.repaired_scopes.add(world.scope)  # whose request needed the repair
        return True

    def _repair_item(self, world: World, base: _Facts, d: _Facts, i: str) -> None:
        typ = world.item_type.get(i)
        if typ is None:
            return  # forged id: nothing hidden can explain it; the recheck rejects
        held = _merged(base.locs.get(i), d.locs.get(i))
        minted = base.minted.get(i, 0) + d.minted.get(i, 0)
        sunk = base.sunk.get(i, 0) + d.sunk.get(i, 0)
        if sunk > 1:
            positions = [p for p, e in enumerate(world.ledger) if e.kind == "sink_item" and e.ref == i]
            for p in positions[1:]:
                j = world.mint_item(typ, HONEYTOKEN)
                world.retag_ledger(p, j)
            sunk = 1
        if held and sunk:
            for loc in held:
                _substitute(world, loc, i, _token(world, typ, i))
            return
        if len(held) > 1:
            pre = [loc for loc in held if base.locs.get(i, {}).get(loc, 0) > 0]
            keep = pre[0] if pre else held[0]
            for loc in held:
                if loc != keep:
                    _substitute(world, loc, i, _token(world, typ, i))
            return
        if minted and not sunk and not held:
            world.sink_item(i, HONEYTOKEN)


def _token(world: World, typ: str, of: str) -> str:
    """A honeytoken that stands for a duplicate of ``of``."""
    j = world.mint_item(typ, HONEYTOKEN)
    world.set_alias(j, of)
    return j


def _substitute(world: World, loc: str, old: str, new: str) -> None:
    kind, key = loc.split(":", 1)
    if kind == "char":
        shard, cid = key.split("/", 1)
        world.remove_item(shard, cid, old)
        world.add_item(shard, cid, new)
    elif kind == "mail":
        items = tuple(new if x == old else x for x in world.mail[key].items)
        world.replace_mail_items(key, items)
    elif kind == "auction":
        world.set_listing_item(key, new)
    else:  # pragma: no cover
        raise ValueError(loc)


def honeytokens(world: World) -> int:
    """Number of hidden honeytoken entries in the ledger."""
    return sum(e.reason == HONEYTOKEN for e in world.ledger)
