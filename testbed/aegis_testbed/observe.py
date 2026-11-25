"""Observation projection π: what players can see of a world.

Players see item *types*, gold, where characters are, the public auction
board, and mail; they do not see internal item/row ids or the economy
ledger.  Everything a distinguisher reads goes through these functions, so
"hidden" in the formal model means exactly "not read here".
"""

from __future__ import annotations

from collections import Counter

from .world import World


def _types(world: World, ids) -> tuple:
    return tuple(sorted(Counter(world.item_type.get(i, "?") for i in ids).items()))


def profile(world: World, cid: str) -> tuple | None:
    """Public profile of a character: shard, gold, item types held."""
    shard = world.locate(cid)
    if shard is None:
        return None
    ch = world.char(shard, cid)
    return shard, ch.gold, _types(world, ch.items)


def board(world: World) -> tuple:
    """Active auction listings as (seller, item type, price)."""
    return tuple(sorted((l.seller, world.item_type.get(l.item, "?"), l.price)
                        for l in world.auction.values() if l.state == "active"))


def presence(world: World) -> tuple:
    return tuple((s, tuple(sorted(chars))) for s, chars in sorted(world.shards.items()))


def mail_between(world: World, frm: str, to: str) -> tuple:
    return tuple(sorted((_types(world, m.items), m.gold) for m in world.mail.values()
                        if m.frm == frm and m.to == to and m.due <= world.now))


def inbox(world: World, cid: str) -> tuple:
    return tuple(sorted((m.frm, _types(world, m.items), m.gold) for m in world.mail.values()
                        if m.to == cid and m.due <= world.now))


def coalition_view(world: World, members) -> tuple:
    """Joint observation of a coalition: every profile, the members' inboxes, the board, presence."""
    chars = sorted({c for s in world.shards.values() for c in s})
    return (
        tuple((c, profile(world, c)) for c in chars),
        tuple((c, inbox(world, c)) for c in sorted(members)),
        board(world),
        presence(world),
    )
