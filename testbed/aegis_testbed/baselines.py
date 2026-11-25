"""Baselines and limits.

SqlConstraintGate
    What a conventional back end gets from declarative constraints in the
    stores it already has: per-table UNIQUE on item ids (each shard's
    inventory table, the mail-attachment table, active auction listings),
    CHECK 0 <= gold <= INT32_MAX, a partial UNIQUE index on sunk item ids in
    the ledger, and character ids unique per shard database.  None of these
    can span tables or databases, and none expresses conservation.

Σ-valid abuse (limits of any state gate)
    Wash trading, RMT gold funnels and vendor botting break no invariant:
    every transition is one an honest player could make.  The Σ-gate admits
    them all; they need behavioural detection, which can feed the shadow
    pipeline through ``ShadowRouter.flag`` like a gate rejection does.
"""

from __future__ import annotations

from collections import Counter

from .economy import Economy
from .gate import SigmaGate
from .oracle import audit
from .sched import drive
from .world import INT32_MAX, World


class SqlConstraintGate:
    def check(self, world: World, ops: list[tuple]) -> list[str]:
        out = []
        for shard, chars in world.shards.items():
            dup = [i for i, n in Counter(i for ch in chars.values() for i in ch.items).items() if n > 1]
            if dup:
                out.append(f"unique_inventory_{shard}: {dup}")
            for cid, ch in chars.items():
                if not 0 <= ch.gold <= INT32_MAX:
                    out.append(f"check_gold: {shard}/{cid}")
        dup = [i for i, n in Counter(i for m in world.mail.values() for i in m.items).items() if n > 1]
        if dup:
            out.append(f"unique_mail_items: {dup}")
        dup = [i for i, n in Counter(l.item for l in world.auction.values() if l.state == "active").items() if n > 1]
        if dup:
            out.append(f"unique_active_listing: {dup}")
        dup = [i for i, n in Counter(e.ref for e in world.ledger if e.kind == "sink_item").items() if n > 1]
        if dup:
            out.append(f"unique_sink: {dup}")
        return out


# ------------------------------------------------------------- Σ-valid abuse
def _wash_trading(econ: Economy) -> None:
    (gem,) = econ.create_char("A", "alt1", gold=5_000, items=("gem",))
    econ.create_char("A", "alt2", gold=5_000)
    a, b = "alt1", "alt2"
    for price in range(500, 3_000, 250):  # ping-pong at rising prices to fake a market
        assert drive(econ.trade_simple("A", a, b, (gem,), price))
        a, b = b, a


def _rmt_funnel(econ: Economy) -> None:
    econ.create_char("A", "buyer")
    farmers = [f"farm{i}" for i in range(8)]
    for f in farmers:
        econ.create_char("A", f, gold=900)
    for f in farmers:
        mid = drive(econ.mail_send("A", f, "buyer", (), 900))
        assert drive(econ.mail_claim("buyer", mid))


def _vendor_bot(econ: Economy) -> None:
    items = econ.create_char("A", "bot", items=("potion",) * 40)
    for iid in items:
        assert drive(econ.vendor_sell("A", "bot", iid))


ABUSE = (
    ("L1", "wash trading between alts", _wash_trading),
    ("L2", "RMT gold funnel to a buyer", _rmt_funnel),
    ("L3", "vendor-loop botting", _vendor_bot),
)


def sigma_valid_abuse() -> list[dict]:
    rows = []
    for key, title, run in ABUSE:
        gate = SigmaGate()
        world = World(gate=gate)
        run(Economy(world))
        rows.append({"id": key, "title": title, "gate_rejects": gate.rejects,
                     "oracle_violations": len(audit(world)), "transactions": gate.stats["checks"]})
    return rows
