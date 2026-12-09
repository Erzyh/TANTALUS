"""Claw-back against TANTALUS in longer incidents (80 and 160 actions after the flag).

    python scripts/clawback_long.py [seeds]

Adds the rows to equiv_results.json under "clawback_long".
"""
import json
import sys

from aegis_testbed.equiv import clawback_study

seeds = int(sys.argv[1]) if len(sys.argv) > 1 else 50
rows = clawback_study(seeds=seeds, honest_sizes=(12, 48, 192), posts=(80, 160))
try:
    prev = json.load(open("equiv_results.json"))
except FileNotFoundError:
    prev = {}
prev["clawback_long"] = rows
json.dump(prev, open("equiv_results.json", "w"), indent=1)
