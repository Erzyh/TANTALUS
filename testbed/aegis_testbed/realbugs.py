"""Real duplication bugs from open-source game servers, replayed as patterns.

Each case re-implements the *mechanism* described in a closed issue or fix
PR (we cite the issue and fix; no server code is copied).  The cases are
written only with the world's existing primitives -- characters (players,
plus pseudo-locations such as the ground, a loot container or a tube),
items, gold, the ledger, and loads from persisted rows -- so the Σ-gate
meets them *without any new constraint*.  That is the point: the gate was
written before these bugs were collected.

    case  source                               mechanism
    G1    AzerothCore PR #21394                looted container gold is reloaded on relog
    G2    AzerothCore PR #6943 (issue #6939)   wrong item deleted from container loot table; refilled on load
    G3    AzerothCore PR #9650                 item recovery restores to any player, more than once
    G4    Paper PR #12610/#12611 (issue #12609) /give item kept in inventory when the drop event is cancelled
    G5    Paper PR #3989 (issue #3871)         instant-death potion dropped with the inventory before it is consumed
    G6    pipeworks PR #92                     items dragged out of a broken tube that also spills them
    G7    pipeworks issue #130                 vacuum tube and player both pick up the same ground item (race)
    G8    pipeworks issue #118 / PR #119       chest dug while its inventory is open; stale move duplicates (race)

AzerothCore PR #2721 ("prevent possible money dupe in mailhandler") is not
replayed: its text does not describe the mechanism.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable

from .oracle import audit, kinds
from .sched import Op, Scheduler
from .world import Char, GateReject, World

SHARD = "A"
GROUND = "@ground"


@dataclass(frozen=True)
class RealBug:
    key: str
    source: str
    url: str
    title: str
    run: Callable[[World, bool], None]  # (world, buggy) -> None


def _txn(w: World, fn) -> bool:
    """Run one server transaction; a gate rejection or refused step returns False."""
    try:
        with w.txn():
            fn()
        return True
    except (GateReject, _Refused):
        return False


class _Refused(Exception):
    pass


def _setup(w: World, *extra: str) -> None:
    with w.txn():
        for cid in ("p", "q", GROUND) + extra:
            w.put_char(SHARD, cid, Char())


def _give(w: World, cid: str, item_type: str) -> str:
    out = []

    def f():
        iid = w.mint_item(item_type, "grant")
        w.add_item(SHARD, cid, iid)
        out.append(iid)
    _txn(w, f)
    return out[0]


def _move(w: World, iid: str, frm: str, to: str, checked: bool = True) -> None:
    if not w.remove_item(SHARD, frm, iid) and checked:
        raise _Refused(f"{frm} does not hold {iid}")
    w.add_item(SHARD, to, iid)


def _load(w: World, cid: str, row: Char) -> None:
    """Load a character/container row from persistent storage (a write)."""
    w.put_char(SHARD, cid, row.copy())


# ----------------------------------------------------------------- G1
def g1_container_gold(w: World, buggy: bool) -> None:
    bag = "@c:bag"
    _setup(w, bag)

    def fill():
        w.mint_gold(40, "grant")
        w.set_gold(SHARD, bag, 40)
        w.add_item(SHARD, bag, w.mint_item("gem", "grant"))
    _txn(w, fill)
    persisted = w.char(SHARD, bag).copy()  # item_loot_money row
    item = next(iter(w.char(SHARD, bag).items))

    def loot_item():  # player loots everything except the gold
        _move(w, item, bag, "p")
        persisted.items.discard(item)
    _txn(w, loot_item)

    def loot_gold():
        g = w.char(SHARD, bag).gold
        w.set_gold(SHARD, bag, 0)
        w.set_gold(SHARD, "p", w.char(SHARD, "p").gold + g)
        if not buggy:
            persisted.gold = 0  # the fix: the looted money row is deleted
    _txn(w, loot_gold)
    _txn(w, lambda: _load(w, bag, persisted))  # log out, log in
    _txn(w, loot_gold)


# ----------------------------------------------------------------- G2
def g2_container_wrong_delete(w: World, buggy: bool) -> None:
    bag = "@c:box"
    _setup(w, bag)
    ids = []

    def fill():
        for t in ("sword", "shield", "potion"):
            iid = w.mint_item(t, "grant")
            w.add_item(SHARD, bag, iid)
            ids.append(iid)
    _txn(w, fill)
    persisted = w.char(SHARD, bag).copy()  # item_loot_items rows

    def loot_first():
        _move(w, ids[0], bag, "p")
        persisted.items.discard(ids[1] if buggy else ids[0])  # bug: deletes another row
    _txn(w, loot_first)
    _txn(w, lambda: _load(w, bag, persisted))  # server restart refills the container


# ----------------------------------------------------------------- G3
def g3_recovery_wrong_player(w: World, buggy: bool) -> None:
    """Recovery re-creates a deleted item as a *new* instance (a faucet).
    The bug lets one recovery row be redeemed by any player, more than once.
    Every step is ledgered, so the result is Σ-valid: an economic dupe that
    no state invariant can see (the faucet itself is the flaw)."""
    _setup(w)
    iid = _give(w, "p", "gem")
    recovery: dict[str, tuple[str, str]] = {}  # row -> (owner, item type)

    def destroy():
        w.remove_item(SHARD, "p", iid)
        w.sink_item(iid, "destroy")
        recovery["row1"] = ("p", w.item_type[iid])
    _txn(w, destroy)

    def restore(to: str):
        def f():
            row = recovery.get("row1")
            if row is None or (not buggy and row[0] != to):
                raise _Refused("no such recovery row for this player")
            w.add_item(SHARD, to, w.mint_item(row[1], "grant"))
            if not buggy:
                recovery.pop("row1")
        return f
    _txn(w, restore("q"))  # redeemed by the wrong player
    _txn(w, restore("p"))  # and again by the owner


# ----------------------------------------------------------------- G4
def g4_give_cancelled_drop(w: World, buggy: bool) -> None:
    _setup(w)

    def give_full_inventory():
        iid = w.mint_item("sword", "grant")
        w.add_item(SHARD, "p", iid)  # /give puts it in the inventory ...
        # ... inventory is full, so it is dropped; a plugin cancels PlayerDropItemEvent
        if buggy:
            w.add_item(SHARD, GROUND, iid)  # the drop entity is spawned anyway
    _txn(w, give_full_inventory)
    for iid in sorted(w.char(SHARD, GROUND).items):
        _txn(w, lambda i=iid: _move(w, i, GROUND, "q"))  # a second player picks it up


# ----------------------------------------------------------------- G5
def g5_instant_death_potion(w: World, buggy: bool) -> None:
    _setup(w)
    potion = _give(w, "p", "potion")
    _give(w, "p", "sword")

    def drink():
        if not buggy:
            w.remove_item(SHARD, "p", potion)  # the fix: consume first
            w.sink_item(potion, "consume")
        for iid in sorted(w.char(SHARD, "p").items):  # the effect kills; inventory drops
            _move(w, iid, "p", GROUND)
        if buggy:
            w.remove_item(SHARD, "p", potion)  # no longer there: affected rows ignored
            w.sink_item(potion, "consume")
    _txn(w, drink)


# ----------------------------------------------------------------- G6
def g6_broken_tube(w: World, buggy: bool) -> None:
    tube = "@tube"
    _setup(w, tube)
    iid = _give(w, "p", "gem")
    _txn(w, lambda: _move(w, iid, "p", tube))  # item travels in the tube

    def drag_out():  # the tube is broken, but its formspec still lets the player take items
        if not buggy:
            raise _Refused("tube is broken")
        w.add_item(SHARD, "p", iid)  # the broken tube's inventory is not cleared
    _txn(w, drag_out)
    _txn(w, lambda: _move(w, iid, tube, GROUND))  # the tube spills its contents on break


# ----------------------------------------------------------------- G7 (race)
def g7_vacuum_race(w: World, buggy: bool) -> None:
    tube = "@tube"
    _setup(w, tube)
    iid = _give(w, "p", "gem")
    _txn(w, lambda: _move(w, iid, "p", GROUND))

    def pick(who: str) -> Op:
        seen = iid in w.char(SHARD, GROUND).items
        yield f"{who}:entity-scan"
        if not seen:
            return False

        def f():
            if buggy:
                w.remove_item(SHARD, GROUND, iid)  # entity._removed not checked
                w.add_item(SHARD, who, iid)
            else:
                _move(w, iid, GROUND, who)
        return _txn(w, f)
    s = Scheduler(script=["player", "tube", "player", "tube"])
    s.spawn("player", pick("q"))
    s.spawn("tube", pick(tube))
    s.run()


# ----------------------------------------------------------------- G8 (race)
def g8_chest_dig(w: World, buggy: bool) -> None:
    chest = "@chest"
    _setup(w, chest)
    iid = _give(w, "p", "shield")
    _txn(w, lambda: _move(w, iid, "p", chest))

    def player_takes() -> Op:
        view = set(w.char(SHARD, chest).items)  # the open formspec's copy
        yield "player:inventory-move"

        def f():
            if iid in view:
                if buggy:
                    w.add_item(SHARD, "q", iid)  # moves from the stale formspec copy
                    w.remove_item(SHARD, chest, iid)
                else:
                    _move(w, iid, chest, "q")
        return _txn(w, f)

    def dig() -> Op:
        yield "digger:dig"

        def f():
            for i in sorted(w.char(SHARD, chest).items):
                _move(w, i, chest, GROUND)  # digging spills the chest
        return _txn(w, f)
    s = Scheduler(script=["player", "digger", "digger", "player"])
    s.spawn("player", player_takes())
    s.spawn("digger", dig())
    s.run()


REAL_BUGS: tuple[RealBug, ...] = (
    RealBug("G1", "AzerothCore #21394", "https://github.com/azerothcore/azerothcore-wotlk/pull/21394",
            "looted container gold reloaded on relog", g1_container_gold),
    RealBug("G2", "AzerothCore #6943", "https://github.com/azerothcore/azerothcore-wotlk/pull/6943",
            "wrong loot row deleted; container refilled", g2_container_wrong_delete),
    RealBug("G3", "AzerothCore #9650", "https://github.com/azerothcore/azerothcore-wotlk/pull/9650",
            "item recovery to any player", g3_recovery_wrong_player),
    RealBug("G4", "Paper #12611", "https://github.com/PaperMC/Paper/pull/12611",
            "/give dupe via cancelled drop event", g4_give_cancelled_drop),
    RealBug("G5", "Paper #3989", "https://github.com/PaperMC/Paper/pull/3989",
            "instant-death potion dropped before consume", g5_instant_death_potion),
    RealBug("G6", "pipeworks #92", "https://github.com/mt-mods/pipeworks/pull/92",
            "items dragged from a broken tube", g6_broken_tube),
    RealBug("G7", "pipeworks #130", "https://github.com/mt-mods/pipeworks/issues/130",
            "vacuum tube / player pickup race", g7_vacuum_race),
    RealBug("G8", "pipeworks #118/#119", "https://github.com/mt-mods/pipeworks/pull/119",
            "chest dug while open", g8_chest_dig),
)


def run_real_bug(bug: RealBug, buggy: bool, make_gate=None) -> dict:
    w = World((SHARD,), gate=make_gate() if make_gate else None)
    bug.run(w, buggy)
    gate = w.gate
    return {
        "violations": sorted(kinds(audit(w))),
        "gate_rejects": sorted(k[7:] for k in getattr(gate, "stats", {}) if k.startswith("reject:")) if gate else [],
        "gate_rejected": bool(gate and getattr(gate, "rejects", 0)),
        "gems": sum(1 for c in w.shards[SHARD].values() for i in c.items if w.item_type.get(i) == "gem"),
    }
