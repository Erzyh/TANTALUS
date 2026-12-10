"""Paired runs over seeds that the reported studies do not use.

    python scripts/wide_pairs.py [first_seed] [last_seed]

Every cell of the transcript study (12 and 48 honest players, bias 0.8 and 0.3, with and without
racing probes) is run for the seeds in [first_seed, last_seed).  Written to wide_pairs.json: per
cell, the number of pairs and the seeds whose contained transcript differs from the null one.
"""
import json
import sys

from aegis_testbed.equiv import _pair

lo = int(sys.argv[1]) if len(sys.argv) > 1 else 200
hi = int(sys.argv[2]) if len(sys.argv) > 2 else 1200
rows = []
for canary in (False, True):
    for honest in (12, 48):
        for bias in (0.8, 0.3):
            bad, n = [], [0, 0, 0]
            for s in range(lo, hi):
                r = _pair(s, canary, honest=honest, pre=20, post=10, bias=bias, funnel=1 if canary else 3)
                for i, k in enumerate(("inflight", "inflight_carried", "inflight_carried_diverged")):
                    n[i] += r[k]
                if not (r["same_requests"] and r["same_views"] and r["same_final"] and r["same_canary"]):
                    bad.append(s)
            rows.append({"probes": canary, "honest": honest, "bias": bias, "pairs": hi - lo, "differ": bad,
                         "inflight": n[0], "inflight_carried": n[1], "inflight_carried_diverged": n[2]})
            print(rows[-1], flush=True)
json.dump({"seeds": [lo, hi], "rows": rows}, open("wide_pairs.json", "w"), indent=1)
print("total pairs", sum(r["pairs"] for r in rows), "differing", sum(len(r["differ"]) for r in rows),
      "in flight at the fork", sum(r["inflight"] for r in rows), "holding an earlier read", sum(r["inflight_carried"] for r in rows),
      "of which the last step read diverged state", sum(r["inflight_carried_diverged"] for r in rows))
