"""Benign multi-player workload.

Honest players act only on their own items and gold, but they act
concurrently: one player's buyout can meet the seller's cancel, a trade can
meet the partner's sale.  On the patched economy the oracle must stay silent
on every run (false-positive calibration); on the flawed economy the same
honest load sometimes trips a flaw with no attacker at all.
"""

from __future__ import annotations

import random
from dataclasses import dataclass
from typing import Callable

from .economy import Economy
from .oracle import Violation, audit
from .sched import Op, Scheduler
from .world import Gate, World

ITEM_TYPES = ("sword", "potion", "gem", "shield")


@dataclass
class WorkloadResult:
    violations: list[Violation]
    errors: int
    ops: int
    gate_rejects: int = 0


def _player(econ: Economy, rng: random.Random, cid: str, peers: list[str], actions: int, counter: list[int]) -> Op:
    """counter = [requests, failed requests]; a failed request (service error
    or gate rejection) is reported to the player, who carries on."""
    for _ in range(actions):
        if econ.locate(cid) is None:
            return
        counter[0] += 1
        try:
            yield from _action(econ, rng, cid, peers)
        except Exception:
            counter[1] += 1
        yield "think"


def _action(econ: Economy, rng: random.Random, cid: str, peers: list[str]) -> Op:
    w = econ.w
    shard = econ.locate(cid)
    me = w.char(shard, cid)
    own = sorted(me.items)
    action = rng.choice(("sell", "mail", "claim", "list", "buy", "cancel", "trade", "trade", "transfer"))
    if action == "sell" and own:
        yield from econ.vendor_sell(shard, cid, rng.choice(own))
    elif action == "mail":
        to = rng.choice(peers)
        if own and rng.random() < 0.5:
            yield from econ.mail_send(shard, cid, to, items=(rng.choice(own),))
        elif me.gold:
            yield from econ.mail_send(shard, cid, to, gold=rng.randint(1, me.gold))
    elif action == "claim":
        for mid in sorted(m for m, mail in w.mail.items() if mail.to == cid):
            yield from econ.mail_claim(cid, mid)
    elif action == "list" and own:
        yield from econ.auction_list(shard, cid, rng.choice(own), rng.randint(10, 200))
    elif action == "buy":
        open_ = sorted(l for l, x in w.auction.items() if x.state == "active" and x.seller != cid)
        if open_:
            yield from econ.auction_buyout(rng.choice(open_), cid)
    elif action == "cancel":
        mine = sorted(l for l, x in w.auction.items() if x.state == "active" and x.seller == cid)
        if mine:
            yield from econ.auction_cancel(rng.choice(mine), cid)
    elif action == "trade":
        partners = sorted(p for p in peers if w.char(shard, p) is not None)
        if partners and own:
            p = rng.choice(partners)
            tid = econ.trade_open(shard, cid, p)
            econ.trade_offer(tid, cid, items=(rng.choice(own),))
            pg = w.char(shard, p).gold
            econ.trade_offer(tid, p, gold=rng.randint(0, pg) if pg else 0)
            econ.trade_accept(tid, cid)
            econ.trade_accept(tid, p)
            yield from econ.trade_execute(tid)
    elif action == "transfer" and rng.random() < 0.3:
        dst = rng.choice([s for s in w.shards if s != shard])
        yield from econ.transfer_char(cid, shard, dst)


def run_workload(
    flaws: frozenset[str] | set[str] = frozenset(),
    *,
    seed: int,
    players: int = 8,
    actions: int = 15,
    make_gate: Callable[[], Gate] | None = None,
) -> WorkloadResult:
    rng = random.Random(seed)
    gate = make_gate() if make_gate else None
    world = World(gate=gate)
    econ = Economy(world, flaws=flaws)
    names = [f"p{i}" for i in range(players)]
    shards = list(world.shards)
    for i, cid in enumerate(names):
        econ.create_char(
            shards[i % len(shards)], cid,
            gold=rng.randint(50, 500),
            items=tuple(rng.choice(ITEM_TYPES) for _ in range(rng.randint(1, 4))),
        )
    counter = [0, 0]
    sched = Scheduler(seed=seed)
    for cid in names:
        prng = random.Random(f"{seed}/{cid}")
        sched.spawn(cid, _player(econ, prng, cid, [n for n in names if n != cid], actions, counter))
    run = sched.run()
    assert not run.errors, run.errors  # request failures are caught per action
    return WorkloadResult(audit(world), counter[1], counter[0], getattr(gate, "rejects", 0))
