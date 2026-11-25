"""Collateral at scale and the levers that reduce it.

Three questions a reader asks about the migration closure:

* harm: a migrated honest player is not sanctioned; what it loses is the
  requests that fail when it is merged back.  ``harm`` is that count over all
  honest post-flag requests.
* scale and locality: the testbed's default world is small and every player
  trades with every other.  Real players trade mostly within a circle (guild,
  friends); ``scale_sweep`` grows the population and adds circles.
* mail delay: many games hold item and gold mail between accounts for a
  while.  The same policy runs in both worlds, so it reveals nothing, and a
  contained account's mail reaches its recipient (and moves it) only at
  delivery.  ``delay_sweep`` measures what that buys and what it costs (the
  funnel to the ring also arrives later, so ring recall drops).
"""

from __future__ import annotations

import random
import time
from collections import Counter

from .oracle import audit
from .sched import Scheduler
from .shadow import ShadowRouter, compare_out_of_band
from .shadow_eval import ITEMS, R_FLAWS, _action, _attacker, _double_sell, _funnel, _loot, _player, run_incident
from .world import World

TANTALUS = {"export": True, "migrate": True, "funnel": 3, "pre": 20, "bias": 0.3, "merge": True}


def _row(res: list, honest: int, **extra) -> dict:
    n = len(res)
    dropped = sum(r.extra["merge"].get("honest_dropped", 0) for r in res)
    asked = sum(r.extra["merge"].get("honest_requests", 0) for r in res)
    return {
        **extra, "honest": honest, "runs": n,
        "some_coalition_detects": sum(bool(r.extra["mirror_violations"]) or r.extra["live_detected"]
                                      or r.extra.get("final_diff", False) for r in res) / n,
        "collateral_frac": sum(r.collateral for r in res) / n / honest,
        "harm": dropped / asked if asked else 0.0,
        "ring_recall": sum(r.ring_recall for r in res) / n,
        "exploit_paid": sum(r.retry_paid_twice for r in res) / n,
    }


def scale_sweep(runs: int = 20, sizes=(48, 192, 768), localities=(0.0, 0.9)) -> list[dict]:
    rows = []
    for honest in sizes:
        n = runs
        for loc in localities:
            res = [run_incident(s, honest=honest, locality=loc, audit_mirror=honest <= 192, **TANTALUS)
                   for s in range(n)]
            rows.append(_row(res, honest, locality=loc))
            print("scale", rows[-1], flush=True)
    return rows


def delay_sweep(runs: int = 20, honest: int = 192, locality: float = 0.9, delays=(0, 100, 300, 1000)) -> list[dict]:
    rows = []
    for d in delays:
        res = [run_incident(s, honest=honest, locality=locality, mail_delay=d, audit_mirror=True, **TANTALUS)
               for s in range(runs)]
        rows.append(_row(res, honest, locality=locality, mail_delay=d))
        print("delay", rows[-1], flush=True)
    return rows


def run_multi(seed: int, *, rings: int = 2, honest: int = 192, locality: float = 0.9, group_size: int = 8,
              pre: int = 20, post: int = 10, stagger: int = 5, bias: float = 0.3, funnel: int = 3) -> dict:
    """Concurrent incidents: ``rings`` rings of four, each with its own
    attacker, exploit at staggered times; every flagged account joins one
    shared shadow S.  Each ring compares its own members' readings after
    every request (the time-resolved distinguisher of each coalition)."""
    rng = random.Random(seed)
    ring_ids = [[f"x{r}_{i}" for i in range(4)] for r in range(rings)]
    honest_ids = [f"h{i}" for i in range(honest)]
    everyone = [c for rr in ring_ids for c in rr] + honest_ids
    router = ShadowRouter(World(), R_FLAWS, export=True, migrate=True, audit_mirror=True)
    hits = set()
    ring_of = {c: r for r, rr in enumerate(ring_ids) for c in rr}

    def probe(cid: str) -> None:
        if router.S is None:
            return
        rr = ring_ids[ring_of[cid]]
        pairs = [(rr[0], c) for c in rr[1:]] if cid == rr[0] else [(rr[0], cid)]
        for a, b in pairs:
            if compare_out_of_band(router, a, b):
                hits.add(ring_of[cid])
    for i, cid in enumerate(everyone):
        router.call("admin", "create_char", "AB"[i % 2], cid, rng.randint(100, 400),
                    tuple(rng.choice(ITEMS) for _ in range(3)))
    groups = {}
    for g in range(0, honest, group_size):
        members = honest_ids[g:g + group_size]
        for c in members:
            groups[c] = [m for m in members if m != c] or [p for p in honest_ids if p != c]
    sched = Scheduler(seed=seed, max_steps=max(100_000, 400 * len(everyone)))
    failed = [0]
    t0 = time.perf_counter()
    for cid in everyone:
        peers = [p for p in everyone if p != cid]
        prng = random.Random(f"{seed}/{cid}")
        if cid in ring_of:
            rr = ring_ids[ring_of[cid]]
            if cid == rr[0]:
                sched.spawn(cid, _attacker(router, prng, cid, peers, set(rr), pre + stagger * ring_of[cid], post,
                                           failed, bias, tuple(rr[1:1 + funnel]), probe))
            else:
                sched.spawn(cid, _player(router, prng, cid, peers, set(rr), pre + post + stagger * ring_of[cid],
                                         failed, bias, probe))
        else:
            sched.spawn(cid, _player(router, prng, cid, peers, set(), pre + post + stagger * (rings - 1), failed,
                                     bias, None, groups.get(cid), locality))
    sched.run()
    elapsed = time.perf_counter() - t0
    honest_set = set(honest_ids)
    flagged = {f[0] for f in router.flags}
    attackers = {rr[0] for rr in ring_ids}
    moved = {c for c, d in router.depth.items() if d >= 1 and "-mule" not in c}
    out = router.merge_back(moved)
    return {
        "flagged_attackers": len(flagged & attackers), "detected_rings": len(hits),
        "invariant_broken": bool(router.mirror_violations),
        "collateral_frac": len(moved & honest_set) / honest,
        "lost": sum(n for c, n in router.dropped_by.items() if c in honest_set),
        "honest_requests": honest * (post + stagger * (rings - 1)),
        "us_per_request": 1e6 * elapsed / max(1, router.stats["requests"]),
        "audit": len(audit(router.R)) + len(audit(router.S)) if router.S else 0,
    }


def multi_sweep(runs: int = 20, ring_counts=(1, 2, 4, 8), honest: int = 192) -> list[dict]:
    rows = []
    for k in ring_counts:
        res = [run_multi(s, rings=k, honest=honest) for s in range(runs)]
        n = len(res)
        rows.append({"rings": k, "honest": honest, "runs": n,
                     "ring_detection": sum(r["detected_rings"] for r in res) / (n * k),
                     "some_coalition_detects": sum(r["invariant_broken"] or r["detected_rings"] > 0 for r in res) / n,
                     "flagged": sum(r["flagged_attackers"] for r in res) / (n * k),
                     "collateral_frac": sum(r["collateral_frac"] for r in res) / n,
                     "lost": sum(r["lost"] for r in res) / max(1, sum(r["honest_requests"] for r in res)),
                     "us_per_request": sorted(r["us_per_request"] for r in res)[n // 2],
                     "audits": sum(r["audit"] for r in res)})
        print("multi", rows[-1], flush=True)
    return rows


def length_sweep(runs: int = 20, posts=(10, 20, 40, 80), honest: int = 192) -> list[dict]:
    """Collateral, lost requests and cost against incident length (post-flag
    actions per player)."""
    rows = []
    for post in posts:
        t0 = time.perf_counter()
        res = [run_incident(s, honest=honest, locality=0.9, audit_mirror=True,
                            **{**TANTALUS, "post": post}) for s in range(runs)]
        rows.append({**_row(res, honest, post=post),
                     "seconds_per_incident": (time.perf_counter() - t0) / runs})
        print("length", rows[-1], flush=True)
    return rows


def run_stream(seed: int, *, close_every: int | None = None, rings: int = 4, honest: int = 192,
               locality: float = 0.9, group_size: int = 8, phases: int = 8, length: int = 10,
               bias: float = 0.3, funnel: int = 3) -> dict:
    """A stream of incidents under periodic closure.  Time runs in ``phases``
    of ``length`` actions per player.  Each of ``rings`` rings starts
    exploiting at a random phase and repeats the exploit every phase until
    its attacker is sanctioned; when an attempt pays twice (only inside S)
    the attacker passes the proceeds to ``funnel`` ring members.  With ``close_every = k`` the operator closes
    the incident at the first phase boundary at which S has been open for k
    phases: migrated accounts merge back, the flagged accounts are banned,
    and S is discarded.  ``None`` never closes before the end.  Every arm
    sees the same players, seeds and ring start times."""
    rng = random.Random(seed)
    ring_ids = [[f"x{r}_{i}" for i in range(4)] for r in range(rings)]
    honest_ids = [f"h{i}" for i in range(honest)]
    honest_set = set(honest_ids)
    everyone = [c for rr in ring_ids for c in rr] + honest_ids
    ring_of = {c: r for r, rr in enumerate(ring_ids) for c in rr}
    router = ShadowRouter(World(), R_FLAWS, export=True, migrate=True, audit_mirror=True)
    for i, cid in enumerate(everyone):
        router.call("admin", "create_char", "AB"[i % 2], cid, rng.randint(100, 400),
                    tuple(rng.choice(ITEMS) for _ in range(3)))
    starts = [rng.randrange(phases) for _ in range(rings)]
    groups = {}
    for g in range(0, honest, group_size):
        members = honest_ids[g:g + group_size]
        for c in members:
            groups[c] = [m for m in members if m != c] or [p for p in honest_ids if p != c]
    prngs = {cid: random.Random(f"{seed}/{cid}") for cid in everyone}
    hits: set[int] = set()
    failed = [0]
    acc = {"sum": 0, "n": 0, "peak": 0}
    ever: set[str] = set()
    watched = Counter()  # ring -> attacker actions served in S
    recall: dict[int, float] = {}

    def sample() -> None:
        inside = len(router.shadowed & honest_set) if router.S is not None else 0
        acc["sum"] += inside
        acc["n"] += 1
        acc["peak"] = max(acc["peak"], inside)

    def probe(cid: str) -> None:
        if router.S is None:
            return
        rr = ring_ids[ring_of[cid]]
        if rr[0] in router.banned:
            return
        pairs = [(rr[0], c) for c in rr[1:]] if cid == rr[0] else [(rr[0], cid)]
        for a, b in pairs:
            if compare_out_of_band(router, a, b):
                hits.add(ring_of[cid])

    def act(cid: str, peers: list[str], n: int):
        ring = set(ring_ids[ring_of[cid]]) if cid in ring_of else set()
        for _ in range(n):
            try:
                yield from _action(router, prngs[cid], cid, peers, ring, bias, groups.get(cid), locality)
            except Exception:
                failed[0] += 1
            if cid in ring_of:
                probe(cid)
                if cid == ring_ids[ring_of[cid]][0] and cid in router.shadowed and \
                        (router.depth.get(cid) == 0 or cid in router.caught):
                    watched[ring_of[cid]] += 1
            else:
                sample()
            yield "think"

    def attack(cid: str, peers: list[str], phase: int):
        rr = ring_ids[ring_of[cid]]
        yield from act(cid, peers, length // 2)
        try:
            item = yield from _loot(router, cid, 10 * phase + 1)
            paid = yield from _double_sell(router, cid, item)
            if all(p is True for p in paid):  # the ring shares proceeds only once the exploit pays
                yield from _funnel(router, cid, rr[1:1 + funnel])
        except Exception:
            failed[0] += 1
        yield from act(cid, peers, length - length // 2)

    opened = None
    for phase in range(phases):
        alive = [c for c in everyone if c not in router.banned]
        sched = Scheduler(seed=seed * 1000 + phase, max_steps=max(100_000, 400 * len(everyone)))
        for cid in alive:
            peers = [p for p in alive if p != cid]
            r = ring_of.get(cid)
            if r is not None and cid == ring_ids[r][0] and phase >= starts[r]:
                sched.spawn(cid, attack(cid, peers, phase))
            else:
                sched.spawn(cid, act(cid, peers, length))
        sched.run()
        if router.S is not None:
            ever |= router.shadowed & honest_set
            opened = phase if opened is None else opened
            last = phase == phases - 1
            if last or (close_every is not None and phase - opened + 1 >= close_every):
                for r, rr in enumerate(ring_ids):
                    if rr[0] in router.shadowed and (router.depth.get(rr[0], 1) == 0 or rr[0] in router.caught):
                        recall[r] = len(router.shadowed & set(rr)) / len(rr)
                router.close_incident()
                opened = None
    attackers = {rr[0] for rr in ring_ids}
    return {
        "contained_mean": acc["sum"] / max(1, acc["n"]) / honest,
        "contained_peak": acc["peak"] / honest,
        "ever_contained": len(ever) / honest,
        "lost": sum(n for c, n in router.dropped_by.items() if c in honest_set),
        "honest_requests": honest * phases * length,
        "detected_rings": len(hits),
        "invariant_broken": bool(router.mirror_violations),
        "sanctioned": len(router.banned & attackers),
        "honest_sanctioned": len(router.banned & honest_set),
        "watched": sum(watched.values()) / max(1, len(watched)),
        "ring_recall": sum(recall.values()) / max(1, len(recall)),
        "closures": router.stats["incidents_closed"],
        "audit_R": len(audit(router.R)),
    }


def stream_sweep(runs: int = 20, periods=(1, 2, 4, None), honest: int = 192, rings: int = 4) -> list[dict]:
    """Periodic closure against never closing, same incident stream."""
    rows = []
    for k in periods:
        res = [run_stream(s, close_every=k, honest=honest, rings=rings) for s in range(runs)]
        n = len(res)
        mean = lambda key: sum(r[key] for r in res) / n
        rows.append({"close_every": k, "honest": honest, "rings": rings, "runs": n,
                     "contained_mean": mean("contained_mean"), "contained_peak": mean("contained_peak"),
                     "ever_contained": mean("ever_contained"),
                     "lost": sum(r["lost"] for r in res) / sum(r["honest_requests"] for r in res),
                     "some_coalition_detects": sum(r["invariant_broken"] or r["detected_rings"] > 0 for r in res) / n,
                     "sanctioned": mean("sanctioned") / rings, "watched": mean("watched"),
                     "ring_recall": mean("ring_recall"), "closures": mean("closures"),
                     "honest_sanctioned": sum(r["honest_sanctioned"] for r in res),
                     "audits": sum(r["audit_R"] for r in res)})
        print("stream", rows[-1], flush=True)
    return rows
