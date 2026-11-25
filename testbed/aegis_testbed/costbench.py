"""System cost of containment: what the defender pays, measured.

  gate      per-transaction Σ-check latency, incremental vs full scan,
            up to 100k characters (bench.py).
  fork      time and memory to fork S from R by full copy, vs world size;
            next to the copy-on-write footprint (accounts whose S state
            actually differs from R), which is what a snapshot-based store
            (MVCC / CoW B-tree) would hold.
  router    end-to-end time per request with no containment (null world:
            the gate rejects the exploit, nobody is diverted) vs. export +
            migration (every R request also mirrored into S, commit-time
            recheck, view export); requests rerouted by the recheck.
  merge     merge-back replay time and volume at incident close.
Wall-clock numbers are CPython on one core; they compare mechanisms, not
production servers.
"""

from __future__ import annotations

import gc
import random
import statistics
import time
import tracemalloc

from .bench import bench_once
from .economy import Economy
from .shadow_eval import run_incident
from .world import World

ITEMS = ("sword", "potion", "gem")


def bench_fork(n_chars: int, seed: int = 0) -> dict:
    world = World()
    econ = Economy(world)
    for i in range(n_chars):
        econ.create_char("AB"[i % 2], f"c{i}", gold=100, items=ITEMS)
    gc.collect()
    tracemalloc.start()
    t0 = time.perf_counter()
    s = world.fork()
    dt = time.perf_counter() - t0
    cur, _peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    del s
    return {"chars": n_chars, "fork_ms": dt * 1000, "fork_mb": cur / 2 ** 20}


def bench_router(honest: int, runs: int = 5) -> list[dict]:
    rows = []
    for name, kw in (("no containment (null)", {"control": True}),
                     ("isolation (singleton, mirrored)", {"policy": "singleton"}),
                     ("ours: export + migrate", {"policy": "singleton", "export": True, "migrate": True})):
        per_req, conflicts, cow, moved, merge_ms, merged = [], [], [], [], [], []
        for s in range(runs):
            t0 = time.perf_counter()
            r = run_incident(s, honest=honest, bias=0.3, funnel=3, live=False, **kw)
            dt = time.perf_counter() - t0
            per_req.append(dt / max(r.extra["requests"], 1) * 1e6)
            conflicts.append(r.extra["commit_conflicts"])
            cow.append(r.extra["cow_accounts"])
            moved.append(r.collateral)
        if "migrate" in kw:
            for s in range(runs):
                t0 = time.perf_counter()
                r = run_incident(s, honest=honest, bias=0.3, funnel=3, live=False, merge=True, **kw)
                merge_ms.append((time.perf_counter() - t0) * 1000)
                merged.append(r.extra["merge"].get("attempted", 0))
        rows.append({
            "honest": honest, "mechanism": name,
            "us_per_request": statistics.median(per_req),
            "commit_conflicts": statistics.mean(conflicts),
            "cow_accounts": statistics.mean(cow), "cow_frac": statistics.mean(cow) / (honest + 4),
            "migrated_honest": statistics.mean(moved),
            "merge_replayed": statistics.mean(merged) if merged else None,
        })
    return rows


def run_costbench(gate_sizes=(1_000, 10_000, 100_000), fork_sizes=(1_000, 10_000, 100_000),
                  router_sizes=(12, 48, 192), runs: int = 5) -> dict:
    return {
        "gate": [bench_once(n, inc, 200) for n in gate_sizes for inc in (True, False)
                 if inc or n <= 10_000],
        "fork": [bench_fork(n) for n in fork_sizes],
        "router": [row for h in router_sizes for row in bench_router(h, runs)],
    }
