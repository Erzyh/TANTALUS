"""Write result files for numbers the paper states that earlier runs only printed.

    python scripts/save_sources.py

* realbugs_results.json: Table II (Sigma-gate vs per-table SQL on G1-G8)
* modelcheck_v2.json["sequential_export_only"], ["sequential_no_export"]:
  the depth at which a split first appears without migration / without export
* hoprings_results.json["graph_accounts"]: size of the Hop transfer graph
"""

from __future__ import annotations

import json
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))

from aegis_testbed.baselines import SqlConstraintGate  # noqa: E402
from aegis_testbed.gate import SigmaGate  # noqa: E402
from aegis_testbed.modelcheck import check  # noqa: E402
from aegis_testbed.realbugs import REAL_BUGS, run_real_bug  # noqa: E402

TB = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")


def main() -> None:
    rows = []
    for b in REAL_BUGS:
        sig = run_real_bug(b, True, SigmaGate)
        rows.append({
            "id": b.key, "source": b.source, "title": b.title, "url": b.url,
            "breaks_sigma": bool(run_real_bug(b, True)["violations"]),
            "sigma_blocks": sig["gate_rejected"], "sigma_rejects": sig["gate_rejects"],
            "sigma_fixed_rejects": run_real_bug(b, False, SigmaGate)["gate_rejects"],
            "sql_left_violations": run_real_bug(b, True, SqlConstraintGate)["violations"],
        })
        print(rows[-1], flush=True)
    json.dump(rows, open(os.path.join(TB, "realbugs_results.json"), "w"), indent=1)

    mc_path = os.path.join(TB, "modelcheck_v2.json")
    mc = json.load(open(mc_path))
    for name, kw in (("sequential_export_only", {"export": True, "migrate": False}),
                     ("sequential_no_export", {"export": False, "migrate": False})):
        for depth in (1, 2, 3):
            r = check(depth=depth, **kw)
            if r.counterexample is not None:
                break
        mc[name] = {"split_at_depth": len(r.counterexample) if r.counterexample else None,
                    "cases": r.sequences, "counterexample": r.counterexample, "reason": r.reason}
        print(name, mc[name], flush=True)
    json.dump(mc, open(mc_path, "w"), indent=1, default=str)

    from aegis_testbed import hoprings
    rings, adj = hoprings.load()
    hp = os.path.join(TB, "hoprings_results.json")
    h = json.load(open(hp))
    h["graph_accounts"] = len(adj)
    json.dump(h, open(hp, "w"), indent=1)
    print("hop graph accounts", len(adj))


if __name__ == "__main__":
    main()
