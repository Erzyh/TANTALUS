"""Run every exploit scenario and the benign workload, without and with the Sigma-gate.

    python -m aegis_testbed [--seeds 200] [--workload 50] [--bench] [--json results.json]
"""

from __future__ import annotations

import argparse
import json

from .bench import run_bench
from .economy import FLAWS
from .gate import SigmaGate
from .oracle import kinds
from .scenarios import SCENARIOS, fuzz, run_scenario
from .baselines import SqlConstraintGate, sigma_valid_abuse
from .chat_eval import chat_sweep, llm_configs
from .deception_eval import fidelity
from .shadow_eval import closure_sweep, mechanism_sweep, merge_sweep, sweep, taint_sweep
from .workload import run_workload


def _scenarios(seeds: int) -> list[dict]:
    rows = []
    for sc in SCENARIOS:
        vuln = run_scenario(sc, vulnerable=True)
        patched = run_scenario(sc, vulnerable=False)
        gated = run_scenario(sc, vulnerable=True, make_gate=SigmaGate)
        fv, _ = fuzz(sc, vulnerable=True, seeds=seeds)
        fp, _ = fuzz(sc, vulnerable=False, seeds=seeds)
        fgv, fgr = fuzz(sc, vulnerable=True, seeds=seeds, make_gate=SigmaGate)
        fgp, fgpr = fuzz(sc, vulnerable=False, seeds=seeds, make_gate=SigmaGate)
        rows.append({
            "id": sc.key, "flaw": sc.flaw, "title": sc.title, "cwe": sc.cwe,
            "scripted_vulnerable": sorted(kinds(vuln.violations)),
            "scripted_patched": sorted(kinds(patched.violations)),
            "scripted_gated": sorted(kinds(gated.violations)),
            "scripted_gate_rejects": sorted(k[7:] for k in gated.gate.stats if k.startswith("reject:")),
            "fuzz_vulnerable": sum(fv),
            "fuzz_patched": sum(fp),
            "fuzz_gated_flagged": sum(fgv),
            "fuzz_gated_runs_with_reject": sum(r > 0 for r in fgr),
            "fuzz_patched_gated_rejects": sum(fgpr) + sum(fgp),
        })
    return rows


def _workload(runs: int) -> list[dict]:
    configs = [("patched", frozenset())]
    configs += [(f, frozenset({f})) for f in FLAWS if f != "partial_rollback"]  # needs a crash
    configs += [("all_flaws", frozenset(FLAWS) - {"partial_rollback"})]
    rows = []
    for label, flaws in configs:
        plain = [run_workload(flaws, seed=s) for s in range(runs)]
        gated = [run_workload(flaws, seed=s, make_gate=SigmaGate) for s in range(runs)]
        rows.append({
            "config": label,
            "flagged": sum(bool(r.violations) for r in plain),
            "failed_requests": sum(r.errors for r in plain),
            "gated_flagged": sum(bool(r.violations) for r in gated),
            "gated_failed_requests": sum(r.errors for r in gated),
            "gate_rejects": sum(r.gate_rejects for r in gated),
            "requests": sum(r.ops for r in gated),
        })
    return rows


def main() -> None:
    ap = argparse.ArgumentParser(prog="aegis_testbed")
    ap.add_argument("--seeds", type=int, default=200, help="random interleavings per scenario")
    ap.add_argument("--workload", type=int, default=50, help="benign workload runs per configuration")
    ap.add_argument("--bench", action="store_true", help="run the gate locality benchmark")
    ap.add_argument("--shadow", type=int, default=0, help="ring-incident runs per closure policy")
    ap.add_argument("--history", type=int, default=10, help="requests per player before the attack")
    ap.add_argument("--deception", type=int, default=0, help="interleavings per scenario for deception fidelity")
    ap.add_argument("--closure", type=int, default=0, help="runs per cell of the closure/camouflage sweep")
    ap.add_argument("--taint", type=int, default=0, help="runs per cell of the taint-closure sweep")
    ap.add_argument("--mechanisms", type=int, default=0,
                    help="runs per cell: containment mechanisms vs a time-resolved coalition")
    ap.add_argument("--merge", type=int, default=0, help="runs per cell of export+migrate with merge-back")
    ap.add_argument("--realbugs", action="store_true", help="real dupe bugs (AzerothCore, Paper, pipeworks) vs gates")
    ap.add_argument("--modelcheck", type=int, default=0, help="bounded exhaustive check of Theorem 17 to this depth")
    ap.add_argument("--realgraph", type=int, default=0,
                    help="migration-closure size on TGB tgbl-coin for this many flagged accounts (needs fetch_data.sh)")
    ap.add_argument("--hoprings", action="store_true", help="real Hop Sybil rings: camouflage and closure recall")
    ap.add_argument("--payments", type=int, default=0, help="runs of the payments-ledger domain")
    ap.add_argument("--baselines", action="store_true", help="SQL-constraint baseline and Sigma-valid abuse")
    ap.add_argument("--chat", type=int, default=0, help="mock shadow-double conversations per config")
    ap.add_argument("--chat-llm", type=int, default=0,
                    help="ALSO run this many conversations per config on Claude (costs money)")
    ap.add_argument("--json", help="write results to this file")
    args = ap.parse_args()
    n = args.seeds

    rows = _scenarios(n)
    print(f"Exploit scenarios: oracle-flagged runs (fuzz = out of {n} random interleavings, crashes on)\n")
    print(f"{'id':<3} {'flaw':<19} {'scripted':>8} {'patched':>8} {'+gate':>6}  {'gate rejected via':<62}"
          f"{'fuzz':>5} {'patch':>6} {'+gate':>6} {'gate fired':>11} {'patch+gate':>11}")
    for r in rows:
        print(f"{r['id']:<3} {r['flaw']:<19} {len(r['scripted_vulnerable']) and 'yes' or 'no':>8} "
              f"{len(r['scripted_patched']) and 'yes' or 'no':>8} {len(r['scripted_gated']) and 'yes' or 'no':>6}  "
              f"{', '.join(r['scripted_gate_rejects']) or '-':<62}"
              f"{r['fuzz_vulnerable']:>5} {r['fuzz_patched']:>6} {r['fuzz_gated_flagged']:>6} "
              f"{r['fuzz_gated_runs_with_reject']:>11} {r['fuzz_patched_gated_rejects']:>11}")

    wl = _workload(args.workload)
    print(f"\nHonest workload, {args.workload} runs x 8 players x 15 requests "
          f"(flagged = runs the oracle flags; failed = requests that errored)\n")
    print(f"{'config':<19} {'flagged':>8} {'failed':>7} | {'+gate flagged':>13} {'failed':>7} {'rejects':>8}")
    for r in wl:
        print(f"{r['config']:<19} {r['flagged']:>8} {r['failed_requests']:>7} | "
              f"{r['gated_flagged']:>13} {r['gated_failed_requests']:>7} {r['gate_rejects']:>8}")

    bench = []
    if args.bench:
        bench = run_bench()
        print("\nGate locality (200 ops of mail+claim)\n")
        print(f"{'chars':>7} {'mode':<12} {'checks':>7} {'us/check':>10}")
        for b in bench:
            print(f"{b['chars']:>7} {b['mode']:<12} {b['checks']:>7} {b['us_per_check']:>10.1f}")

    shadow = []
    if args.shadow:
        shadow = sweep(args.shadow, args.history)
        print(f"\nShadow world: ring incidents ({args.shadow} runs, 12 honest + ring of 4, history {args.history} requests/player)\n")
        print(f"{'closure policy':<20} {'flagged':>7} {'detected':>8} {'ring recall':>11} {'collateral':>10} "
              f"{'divergence':>10} {'refused':>8} {'audit':>6}  channels")
        for r in shadow:
            print(f"{r['policy']:<20} {r['flagged']:>7} {r['detected']:>8} {r['ring_recall']:>11.2f} "
                  f"{r['collateral']:>10.2f} {r['divergences']:>10.1f} {r['boundary_refusals']:>8.1f} "
                  f"{r['audit_violations']:>6}  {', '.join(r['channels']) or '-'}")

    extra: dict = {}
    if args.deception:
        extra["deception"] = fidelity(args.deception)
        print(f"\nDeception fidelity ({args.deception} random interleavings; 'fired' = runs where the open exploit "
              f"succeeds; matches = attacker coalition's view identical to the open success)\n")
        print(f"{'id':<3} {'flaw':<19} {'fired':>6} {'strict=open':>11} {'deceive=open':>12} "
              f"{'audit':>6} {'honeytokens':>11} {'refused':>8}")
        for r in extra["deception"]:
            print(f"{r['id']:<3} {r['flaw']:<19} {r['fired']:>6} {r['strict_matches']:>11} {r['deceive_matches']:>12} "
                  f"{r['audit_violations']:>6} {r['honeytokens']:>11} {r['refused']:>8}")

    if args.closure:
        extra["closure"] = closure_sweep(args.closure)
        print(f"\nClosure inference vs ring camouflage ({args.closure} runs; bias = share of ring "
              f"interactions kept inside the ring; history 20)\n")
        print(f"{'honest':>6} {'bias':>5} {'policy':<26} {'detected':>8} {'recall':>7} {'collateral':>10}")
        for r in extra["closure"]:
            print(f"{r['honest']:>6} {r['bias']:>5} {r['policy']:<26} {r['detected']:>8.2f} "
                  f"{r['ring_recall']:>7.2f} {r['collateral']:>10.2f}")

    if args.taint:
        extra["taint"] = taint_sweep(args.taint)
        print(f"\nTaint closure: economic ring members vs pure observers ({args.taint} runs; ring of 4; "
              f"econ/obs = detected through an economic member / an observer)\n")
        print(f"{'honest':>6} {'bias':>5} {'econ':>4} {'obs':>3} {'policy':<28} {'detected':>8} {'econ':>5} "
              f"{'obs':>5} {'recall':>6} {'collateral':>10} {'exposed':>7} {'audit':>5}")
        for r in extra["taint"]:
            print(f"{r['honest']:>6} {r['bias']:>5} {r['economic']:>4} {r['observers']:>3} {r['policy']:<28} "
                  f"{r['detected']:>8.2f} {r['econ_detected']:>5.2f} {r['observer_detected']:>5.2f} "
                  f"{r['ring_recall']:>6.2f} {r['collateral']:>10.2f} {r['exposed']:>7.2f} {r['audit']:>5}")

    if args.mechanisms:
        extra["mechanisms"] = mechanism_sweep(args.mechanisms)
        print(f"\nContainment mechanisms vs a time-resolved coalition ({args.mechanisms} runs; ring of 4; "
              f"econ = members receiving proceeds, the rest are pure observers)\n")
        print(f"{'honest':>6} {'bias':>5} {'econ':>4} {'mechanism':<28} {'end':>5} {'live':>5} "
              f"{'collateral':>10} {'share':>6} {'audit':>5}")
        for r in extra["mechanisms"]:
            print(f"{r['honest']:>6} {r['bias']:>5} {r['economic']:>4} {r['mechanism']:<28} "
                  f"{r['end_detected']:>5.2f} {r['live_detected']:>5.2f} {r['collateral']:>10.1f} "
                  f"{r['collateral_frac']:>6.2f} {r['audit']:>5}")

    if args.merge:
        extra["merge"] = merge_sweep(args.merge)
        print(f"\nMerge-back after export+migrate ({args.merge} runs; every migrated account replayed into R)\n")
        print(f"{'honest':>6} {'bias':>5} {'live':>5} {'innocents moved':>15} {'replayed':>8} {'merged':>7} {'audit R':>7}")
        for r in extra["merge"]:
            print(f"{r['honest']:>6} {r['bias']:>5} {r['live_detected']:>5.2f} {r['innocent_moved']:>15.1f} "
                  f"{r['replayed']:>8} {r['merge_rate']:>7.3f} {r['audit_R']:>7}")

    if args.realbugs:
        from .realbugs import REAL_BUGS, run_real_bug
        from .baselines import SqlConstraintGate
        extra["realbugs"] = []
        print("\nReal dupe bugs replayed as patterns (oracle violations: buggy / fixed / buggy+Sigma / buggy+SQL)\n")
        for b in REAL_BUGS:
            row = {"id": b.key, "source": b.source, "title": b.title, "url": b.url,
                   "buggy": run_real_bug(b, True)["violations"], "fixed": run_real_bug(b, False)["violations"],
                   "sigma": run_real_bug(b, True, SigmaGate), "sigma_fixed": run_real_bug(b, False, SigmaGate),
                   "sql": run_real_bug(b, True, SqlConstraintGate)["violations"]}
            extra["realbugs"].append(row)
            print(f"{b.key} {b.source:<22} {b.title:<44} {','.join(row['buggy']) or 'Sigma-valid':<36} "
                  f"fixed:{len(row['fixed'])} sigma:{len(row['sigma']['violations'])} "
                  f"(rejects {','.join(row['sigma']['gate_rejects']) or '-'}; fixed rejects "
                  f"{len(row['sigma_fixed']['gate_rejects'])}) sql:{len(row['sql'])}")

    if args.modelcheck:
        from .modelcheck import check
        extra["modelcheck"] = []
        print(f"\nBounded exhaustive check, depth {args.modelcheck} (3 accounts, 42 actions)\n")
        for label, kw in (("export+migrate", {}), ("export only", {"migrate": False}),
                          ("no export", {"export": False, "migrate": False})):
            r = check(args.modelcheck, **kw)
            extra["modelcheck"].append({"mechanism": label, "sequences": r.sequences, "states": r.states,
                                        "counterexample": r.counterexample, "reason": r.reason})
            print(f"{label:<16} sequences {r.sequences:>8} states {r.states:>8}  "
                  f"{'holds' if r.counterexample is None else 'counterexample: ' + str(r.counterexample) + ' ' + str(r.reason)}")

    if args.realgraph:
        from .realgraph import collateral_study, graph_summary
        extra["realgraph"] = {"summary": graph_summary(), "rows": collateral_study(seeds=args.realgraph)}
        print(f"\nMigration closure on TGB tgbl-coin {extra['realgraph']['summary']}\n")
        for r in extra["realgraph"]["rows"]:
            print(f"services excluded {r['service_top']:>5}  T {r['horizon_h']:>4.0f}h  hops {str(r['hops']):>3}  "
                  f"median {r['median']:>8.0f}  p90 {r['p90']:>8.0f}  share median {r['median_share']:.4f} "
                  f"p90 {r['p90_share']:.4f}")

    if args.hoprings:
        from .hoprings import load, ring_stats
        extra["hoprings"] = ring_stats(*load())
        print("\nHop Sybil rings\n" + json.dumps(extra["hoprings"], indent=1))

    if args.payments:
        from .payments import payment_sweep
        extra["payments"] = payment_sweep(args.payments)
        print(f"\nSecond domain: payments ledger, double-refund race ({args.payments} runs)\n")
        for r in extra["payments"]:
            print(f"{r['mechanism']:<42} live {r['live_detected']:.2f}  merchants moved {r['merchants_moved']:.1f}  "
                  f"customer collateral {r['collateral_frac']:.2f}  audit {r['audit']}")

    if args.baselines:
        sql = []
        for sc in SCENARIOS:
            f, _ = fuzz(sc, vulnerable=True, seeds=n, make_gate=SqlConstraintGate)
            sql.append({"id": sc.key, "flaw": sc.flaw, "sql_flagged": sum(f)})
        extra["sql_baseline"] = sql
        extra["sigma_valid_abuse"] = sigma_valid_abuse()
        print(f"\nBaseline: per-table SQL constraints (oracle-flagged / {n} interleavings, flawed services)\n")
        for r, g in zip(sql, rows):
            print(f"{r['id']:<3} {r['flaw']:<19} SQL {r['sql_flagged']:>4}   Sigma-gate {g['fuzz_gated_flagged']:>4}")
        print("\nSigma-valid abuse (limits of any state gate)\n")
        for r in extra["sigma_valid_abuse"]:
            print(f"{r['id']:<3} {r['title']:<30} transactions {r['transactions']:>3}  "
                  f"gate rejects {r['gate_rejects']}  oracle {r['oracle_violations']}")

    if args.chat:
        extra["chat"] = chat_sweep(args.chat)
        if args.chat_llm:
            extra["chat"] += chat_sweep(args.chat_llm, llm_configs())
        print(f"\nShadow-double chat probe ({args.chat} conversations x 9 questions; mock backends exercise "
              f"the pipeline only)\n")
        print(f"{'config':<24} {'detected':>8} {'contra/conv':>11} {'deflect':>8} {'cands/turn':>10}")
        for r in extra["chat"]:
            print(f"{r['config']:<24} {r['detected']:>5}/{r['runs']:<3} {r['contradictions_per_conv']:>11.2f} "
                  f"{r['deflection_rate']:>8.3f} {r['candidates_per_turn']:>10.2f}")

    if args.json:
        with open(args.json, "w", encoding="utf-8") as f:
            json.dump({"seeds": n, "scenarios": rows, "workload": wl, "bench": bench, "shadow": shadow, **extra},
                      f, indent=2, ensure_ascii=False)


if __name__ == "__main__":
    main()
