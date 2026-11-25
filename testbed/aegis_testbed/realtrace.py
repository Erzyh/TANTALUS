"""Trace-driven run of the full router on real transfers (TGB ``tgbl-coin``).

``realgraph.py`` estimates the migration closure analytically.  Here every
transfer of a real time window is issued as a request through the shadow
router (view export, copy-on-write migration, commit-time validation by
execution), with a sender flagged at t0.  The run reports

* collateral: accounts migrated, over the accounts active in the window;
* the mirror invariant (Lemma 1), checked at regular checkpoints;
* router cost per request at the trace's real population.

Service accounts (the top accounts by degree) can be declared operator-held
private state (Lemma 2), as a game's vendor and auction house are.  Every
account starts with a balance large enough that no transfer fails, so the
replay follows the trace exactly.  Data: CC BY-NC, fetched by fetch_data.sh,
not redistributed.
"""

from __future__ import annotations

import random
import time

import numpy as np

from .payments import Payments
from .realgraph import degrees, load_coin
from .sched import drive
from .shadow import ShadowRouter, singleton
from .world import World

START = 10**6


def replay(g: dict, seed_acct: int, t0: int, horizon: int, warm: int, service: set[int],
           checkpoints: int = 20) -> dict:
    ts, src, dst = g["ts"], g["src"], g["dst"]
    lo, mid, hi = np.searchsorted(ts, [t0 - warm, t0, t0 + horizon])
    edges = list(zip(src[lo:hi].tolist(), dst[lo:hi].tolist()))
    accounts = sorted({a for e in edges for a in e} | {seed_acct})
    priv = {f"a{a}" for a in accounts if a in service}

    class Econ(Payments):
        private_merchants = False

        def is_private(self, cid: str) -> bool:
            return cid in priv

    # dual=False: the write closure, an upper bound that holds whatever balances the accounts have
    r = ShadowRouter(World(("A",)), (), singleton, economy=Econ, export=True, migrate=True, dual=False)
    for a in accounts:
        r.call("admin", "create_char", "A", f"a{a}", START, ())
    x = f"a{seed_acct}"
    n_warm = int(mid - lo)
    every = max(1, (len(edges) - n_warm) // checkpoints)
    violations, checks = 0, 0
    t_start = None
    for i, (s, d) in enumerate(edges):
        if i == n_warm:
            r.flag(x, ["trace"])
            t_start = time.perf_counter()
        drive(r.request(f"a{s}", "transfer", "A", f"a{s}", f"a{d}", 1))
        if i >= n_warm and (i - n_warm) % every == every - 1:
            checks += 1
            violations += bool(r.mirror_diff())
    if r.S is None:
        r.flag(x, ["trace"])
        t_start = time.perf_counter()
    elapsed = time.perf_counter() - t_start
    post = len(edges) - n_warm
    active = {a for e in edges[n_warm:] for a in e} - service
    moved = {c for c, dep in r.depth.items() if dep >= 1}
    violations += bool(r.mirror_diff())
    return {
        "post_requests": post, "active": len(active), "migrated": len(moved),
        "collateral_frac": len(moved) / max(1, len(active)),
        "violations": violations, "checks": checks + 1,
        "us_per_request": 1e6 * elapsed / max(1, post),
        "outcome_divergences": r.stats["outcome_divergences"],
        "conflicts": r.stats["commit_conflicts"],
    }


def trace_study(seeds: int = 20, horizons=(3600, 6 * 3600, 86400), service_top=(0, 100), warm: int = 3600,
                rng_seed: int = 0) -> list[dict]:
    g = load_coin()
    ts = g["ts"]
    order = np.argsort(-degrees(g))
    rng = random.Random(rng_seed)
    t_lo, t_hi = ts[len(ts) // 10], ts[-len(ts) // 10]
    lo_i, hi_i = np.searchsorted(ts, [t_lo, t_hi])
    picks = []
    while len(picks) < seeds:  # flagged accounts: senders of random transfers, as in realgraph.py
        e = rng.randrange(lo_i, hi_i)
        picks.append((int(g["src"][e]), int(ts[e])))
    rows = []
    for top in service_top:
        service = set(order[:top].tolist())
        for horizon in horizons:
            res = [replay(g, a, t0, horizon, warm, service) for a, t0 in picks if a not in service]
            fr = sorted(r["collateral_frac"] for r in res)
            boot = random.Random(1)
            meds = sorted(sorted(boot.choice(fr) for _ in fr)[len(fr) // 2] for _ in range(2000))
            mg = sorted(r["migrated"] for r in res)
            rows.append({
                "service_top": top, "horizon_h": horizon / 3600, "runs": len(res),
                "median_collateral_frac": fr[len(fr) // 2], "p90_collateral_frac": fr[int(0.9 * (len(fr) - 1))],
                "median_ci95": [meds[50], meds[1949]], "max_collateral_frac": fr[-1],
                "median_migrated": mg[len(mg) // 2],
                "median_active": sorted(r["active"] for r in res)[len(res) // 2],
                "median_requests": sorted(r["post_requests"] for r in res)[len(res) // 2],
                "violations": sum(r["violations"] for r in res), "checks": sum(r["checks"] for r in res),
                "outcome_divergences": sum(r["outcome_divergences"] for r in res),
                "median_us_per_request": sorted(r["us_per_request"] for r in res)[len(res) // 2],
            })
            print("trace", rows[-1], flush=True)
    return rows
