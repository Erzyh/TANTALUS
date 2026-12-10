"""Compare result files with the copies kept in another folder.

    python scripts/diff_results.py results_before_inflight_fix [name ...]

Prints every numeric or string leaf that differs.  Timings (keys containing "us_per", "seconds",
"ms", "elapsed", "time") are skipped.
"""
import glob
import json
import os
import sys

SKIP = ("us_per", "seconds", "_ms", "elapsed", "time", "_us", "wall", "tps", "rate_per_s")
old_dir = sys.argv[1]
names = sys.argv[2:] or sorted(os.path.basename(p) for p in glob.glob(os.path.join(old_dir, "*.json")))


def leaves(x, path=""):
    if isinstance(x, dict):
        for k, v in x.items():
            yield from leaves(v, f"{path}/{k}")
    elif isinstance(x, list):
        for i, v in enumerate(x):
            yield from leaves(v, f"{path}[{i}]")
    else:
        yield path, x


for name in names:
    if not name.endswith(".json"):
        name += ".json"
    if not os.path.exists(name):
        continue
    if os.path.getmtime(name) <= os.path.getmtime(os.path.join(old_dir, name)):
        print(f"-- {name}: not rerun")
        continue
    a = dict(leaves(json.load(open(os.path.join(old_dir, name)))))
    b = dict(leaves(json.load(open(name))))
    diff = []
    for k in sorted(set(a) | set(b)):
        if any(s in k.lower() for s in SKIP):
            continue
        va, vb = a.get(k, "<absent>"), b.get(k, "<absent>")
        if va != vb:
            if isinstance(va, float) and isinstance(vb, float) and abs(va - vb) < 1e-12:
                continue
            diff.append((k, va, vb))
    print(f"-- {name}: {len(diff)} of {len(b)} leaves differ")
    for k, va, vb in diff[:40]:
        print("   ", k, va, "->", vb)
    if len(diff) > 40:
        print("    ...", len(diff) - 40, "more")
