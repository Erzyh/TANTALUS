"""Rerun every testbed sweep that needs no paid API (the block of reproduce.py), with timings."""
import json
import sys
import time

from aegis_testbed.ablation import ablation_sweep
from aegis_testbed.comparison import comparison_sweep
from aegis_testbed.costbench import run_costbench
from aegis_testbed.levers import delay_sweep, length_sweep, multi_sweep, scale_sweep, stream_sweep
from aegis_testbed.payments import payment_sweep
from aegis_testbed.realtrace import trace_study
from aegis_testbed.shadow_eval import mechanism_sweep, merge_sweep
from aegis_testbed.statdist import study

JOBS = (
    ("mechanism_results", lambda: mechanism_sweep(30)), ("merge_results", lambda: merge_sweep(30)),
    ("payments_results", lambda: payment_sweep(30)), ("comparison_results", lambda: comparison_sweep(30)),
    ("ablation_results", lambda: ablation_sweep(30)), ("costbench_results", lambda: run_costbench(runs=5)),
    ("levers_results", lambda: {"scale": scale_sweep(20, sizes=(48, 192, 768, 3072)), "delay": delay_sweep(20)}),
    ("statdist_results", lambda: study(seeds=300, honest_sizes=(12, 48))),
    ("concurrency_results", lambda: {"multi192": multi_sweep(20, (1, 2, 4, 8), 192),
                                     "multi768": multi_sweep(20, (1, 2, 4, 8), 768), "length": length_sweep(20)}),
    ("stream_results", lambda: {"stream192": stream_sweep(20, (1, 2, 4, None), 192),
                                "stream768": stream_sweep(20, (1, 2, 4, None), 768)}),
    ("realtrace_results", lambda: trace_study(200)),
)
only = set(sys.argv[1:])
for name, fn in JOBS:
    if only and name not in only:
        continue
    t = time.time()
    json.dump(fn(), open(name + ".json", "w"), indent=1)
    print("wrote", name, round(time.time() - t, 1), "s", flush=True)
