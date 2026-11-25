"""Gate locality benchmark: per-transaction check cost vs world size.

Populates a world of N characters (3 items, 100 gold each) without a gate,
attaches the gate (one bind scan, not timed), then times only the gate's
check over a fixed mix of item/gold mails and claims between random players.
"""

from __future__ import annotations

import random

from .economy import Economy
from .gate import SigmaGate
from .sched import drive
from .world import World

ITEMS = ("sword", "potion", "gem")


def bench_once(n_chars: int, incremental: bool, n_ops: int = 200, seed: int = 0) -> dict:
    rng = random.Random(seed)
    world = World()
    econ = Economy(world)
    names = [f"c{i}" for i in range(n_chars)]
    for i, cid in enumerate(names):
        econ.create_char("AB"[i % 2], cid, gold=100, items=ITEMS)
    gate = SigmaGate(incremental=incremental)
    world.gate = gate
    for _ in range(n_ops // 2):
        a, b = rng.sample(names, 2)
        shard = world.locate(a)
        held = sorted(world.char(shard, a).items)
        if held and rng.random() < 0.5:
            mid = drive(econ.mail_send(shard, a, b, items=(rng.choice(held),)))
        else:
            mid = drive(econ.mail_send(shard, a, b, gold=1))
        if mid is not None:
            drive(econ.mail_claim(b, mid))
    checks = gate.stats["checks"]
    return {
        "chars": n_chars,
        "mode": "incremental" if incremental else "full",
        "checks": checks,
        "rejects": gate.rejects,
        "us_per_check": gate.check_ns / max(checks, 1) / 1000,
    }


def run_bench(sizes=(100, 1_000, 10_000), n_ops: int = 200) -> list[dict]:
    return [bench_once(n, inc, n_ops) for n in sizes for inc in (True, False)]
