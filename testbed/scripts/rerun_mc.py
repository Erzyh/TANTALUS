"""Exhaustive checks (the block of reproduce.py), with timings.  `python scripts/rerun_mc.py [full]`."""
import json
import sys
import time

from aegis_testbed import modelcheck
from aegis_testbed.modelcheck import check, check_interleaved, check_triples

full = "full" in sys.argv
seeded = "seeded" in sys.argv  # x starts with value that exists only in S
modelcheck.SEED = seeded
FL = ("sell_race", "trade_toctou", "auction_race")
out = {}
for name, fn in (
    ("sequential", lambda: check(depth=4 if full else 3, stop_at_first=False)),
    ("interleaved", lambda: check_interleaved(prefix=2 if full else 1, recheck=True, stop_at_first=False)),
    ("interleaved_flawed", lambda: check_interleaved(prefix=1, stop_at_first=False, flaws=FL)),
    ("triples_flawed", lambda: check_triples(stop_at_first=False, flaws=FL)),
    ("without_validation", lambda: check_interleaved(prefix=0, recheck=False)),
):
    t = time.time()
    r = fn()
    out[name] = {"sequences": r.sequences, "counterexample": repr(r.counterexample) if r.counterexample else None,
                 "seconds": round(time.time() - t, 1)}
    print(name, out[name], flush=True)
    json.dump(out, open("modelcheck_twin%s%s.json" % ("_seeded" if seeded else "", "_full" if full else ""), "w"), indent=1)
