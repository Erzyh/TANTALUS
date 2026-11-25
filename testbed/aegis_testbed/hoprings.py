"""Real Sybil rings (Hop Protocol airdrop, 907 published groups).

Used for two measurements, with a caveat stated up front: Hop built these
groups *from the same transfer graph* (funder/sweeper clustering plus
bounty reports), so graph closures are evaluated on rings that are
graph-visible by construction.  The numbers are therefore a best case for
closure inference, and the honest use is calibration:

  * intra-ring share: of a ring member's transfers to known accounts, the
    fraction that stays inside the ring -- the real counterpart of the
    simulation's ``bias`` (Theorem 14's camouflage parameter);
  * the recall/collateral of k-hop and weight-threshold closures from one
    flagged member.

Data: github.com/hop-protocol/hop-airdrop (no LICENSE; fetched at run time
by fetch_data.sh, not redistributed).
"""

from __future__ import annotations

import glob
import json
import os
import random
from collections import Counter, defaultdict

import numpy as np

DATA = os.path.join(os.path.dirname(__file__), "..", "data", "hop")


def _norm(a: str) -> str:
    a = a.strip().lower()
    return "0x" + a[2:] if a.startswith("\\x") else a


def load(max_files: int | None = None):
    groups = json.load(open(os.path.join(DATA, "groups.json")))
    rings = [sorted({_norm(a) for a in g["eliminatedAddresses"]}) for g in groups]
    rings = [r for r in rings if len(r) >= 2]
    files = sorted(glob.glob(os.path.join(DATA, "transfers", "*", "*.csv")))[:max_files]
    import pyarrow.csv as pacsv
    w: Counter = Counter()
    for f in files:
        t = pacsv.read_csv(f)
        for s, d in zip(t["from"].to_pylist(), t["to"].to_pylist()):
            if s is None or d is None:
                continue
            s, d = _norm(s), _norm(d)
            if s != d:
                w[(s, d) if s < d else (d, s)] += 1
    adj: dict[str, Counter] = defaultdict(Counter)
    for (a, b), n in w.items():
        adj[a][b] += n
        adj[b][a] += n
    return rings, adj


def ring_stats(rings, adj, service_top: int = 100, seeds_per_ring: int = 1, rng_seed: int = 0) -> dict:
    deg = {a: len(nb) for a, nb in adj.items()}
    service = set(sorted(deg, key=deg.get, reverse=True)[:service_top])
    rng = random.Random(rng_seed)
    shares, sizes = [], []
    pol = defaultdict(lambda: {"recall": [], "collateral": []})
    for ring in rings:
        rs = set(ring)
        sizes.append(len(ring))
        inside = total = 0
        for a in ring:
            for b, n in adj.get(a, {}).items():
                if b in service:
                    continue
                total += n
                inside += n if b in rs else 0
        if total:
            shares.append(inside / total)
        present = [a for a in ring if a in adj]
        if not present:
            continue
        for x in rng.sample(present, min(seeds_per_ring, len(present))):
            for name, c in _closures(adj, x, service).items():
                pol[name]["recall"].append(len(c & rs) / len(rs))
                pol[name]["collateral"].append(len(c - rs))
    out = {
        "rings": len(rings), "members": int(sum(sizes)),
        "ring_size_median": float(np.median(sizes)), "ring_size_p90": float(np.percentile(sizes, 90)),
        "intra_share_median": float(np.median(shares)), "intra_share_p25": float(np.percentile(shares, 25)),
        "intra_share_p75": float(np.percentile(shares, 75)),
        "frac_rings_below_0.5": float(np.mean(np.array(shares) < 0.5)),
        "policies": {k: {"recall_mean": float(np.mean(v["recall"])),
                         "full_recall": float(np.mean(np.array(v["recall"]) == 1.0)),
                         "collateral_median": float(np.median(v["collateral"])),
                         "collateral_p90": float(np.percentile(v["collateral"], 90))}
                     for k, v in pol.items()},
    }
    return out


def _closures(adj, x, service) -> dict[str, set]:
    def khop(k, min_w=1):
        seen, frontier = {x}, {x}
        for _ in range(k):
            nxt = set()
            for a in frontier:
                for b, n in adj.get(a, {}).items():
                    if n >= min_w and b not in seen and b not in service:
                        nxt.add(b)
            seen |= nxt
            frontier = nxt
        return seen

    def component(min_w):
        seen, stack = {x}, [x]
        while stack and len(seen) < 200000:
            a = stack.pop()
            for b, n in adj.get(a, {}).items():
                if n >= min_w and b not in seen and b not in service:
                    seen.add(b)
                    stack.append(b)
        return seen
    return {"1-hop": khop(1), "2-hop": khop(2), "component w>=2": component(2), "component w>=5": component(5)}
