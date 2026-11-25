"""Independent economy-invariant oracle.

The oracle reads only the stored state and the ledger -- never the services,
the scheduler, or a gate -- so it scores every configuration by one external
standard (cf. the non-circularity check of OSCAR / OSCAR-Net).  A test
enforces that this module imports nothing from the economy or scenarios.

Invariants
  item_duplicated       a minted item id is held in more than one place
  item_forged           an item id is held that the ledger never minted
  item_vanished         a minted, unsunk item is held nowhere
  item_sunk_twice       the ledger sinks one item id more than once
  item_resurrected      a sunk item id is still held somewhere
  gold_conservation     gold held != gold minted - gold sunk
  balance_out_of_range  a stored balance is negative or above the int32 cap
  character_duplicated  one character id lives on more than one shard
"""

from __future__ import annotations

from collections import Counter, defaultdict
from dataclasses import dataclass

from .world import INT32_MAX, World

KINDS = (
    "item_duplicated",
    "item_forged",
    "item_vanished",
    "item_sunk_twice",
    "item_resurrected",
    "gold_conservation",
    "balance_out_of_range",
    "character_duplicated",
)


@dataclass(frozen=True)
class Violation:
    kind: str
    detail: str


def audit(world: World) -> list[Violation]:
    out: list[Violation] = []
    where: dict[str, list[str]] = defaultdict(list)
    shards_of: dict[str, list[str]] = defaultdict(list)
    held_gold = 0

    for shard, chars in world.shards.items():
        for cid, ch in chars.items():
            shards_of[cid].append(shard)
            held_gold += ch.gold
            if not 0 <= ch.gold <= INT32_MAX:
                out.append(Violation("balance_out_of_range", f"{shard}/{cid} gold={ch.gold}"))
            for iid in ch.items:
                where[iid].append(f"{shard}/{cid}")
    for mid, m in world.mail.items():
        held_gold += m.gold
        if m.gold < 0:
            out.append(Violation("balance_out_of_range", f"mail/{mid} gold={m.gold}"))
        for iid in m.items:
            where[iid].append(f"mail/{mid}")
    for lid, l in world.auction.items():
        if l.state == "active":
            where[l.item].append(f"auction/{lid}")

    minted = Counter(e.ref for e in world.ledger if e.kind == "mint_item")
    sunk = Counter(e.ref for e in world.ledger if e.kind == "sink_item")
    gold_in = sum(e.amount for e in world.ledger if e.kind == "mint_gold")
    gold_out = sum(e.amount for e in world.ledger if e.kind == "sink_gold")

    for iid, n in sorted(sunk.items()):
        if n > 1:
            out.append(Violation("item_sunk_twice", f"{iid} sunk {n}x"))
    for iid, locs in sorted(where.items()):
        if len(locs) > 1:
            out.append(Violation("item_duplicated", f"{iid} at {', '.join(locs)}"))
        if iid not in minted:
            out.append(Violation("item_forged", f"{iid} at {', '.join(locs)}"))
        elif iid in sunk:
            out.append(Violation("item_resurrected", f"{iid} sunk but at {', '.join(locs)}"))
    for iid in sorted(minted):
        if iid not in sunk and iid not in where:
            out.append(Violation("item_vanished", iid))

    if held_gold != gold_in - gold_out:
        out.append(
            Violation("gold_conservation", f"held {held_gold} vs ledger {gold_in - gold_out} "
                      f"(diff {held_gold - (gold_in - gold_out):+d})")
        )
    for cid, shards in sorted(shards_of.items()):
        if len(shards) > 1:
            out.append(Violation("character_duplicated", f"{cid} on {', '.join(shards)}"))
    return out


def kinds(violations: list[Violation]) -> set[str]:
    return {v.kind for v in violations}
