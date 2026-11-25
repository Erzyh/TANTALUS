"""Run the randomized search and the bounded exhaustive checks with the
conformance checker attached (aegis_testbed/conformance.py): every transition
of the Python router must be a step of the Lean model in formal/Mirror.lean.

    python scripts/conformance_run.py stress      # 2,800 random schedules, ten configurations
    python scripts/conformance_run.py mc          # exhaustive checks (depth 3, interleaved pairs and triples)
    python scripts/conformance_run.py mcfull      # the largest bound: four requests (hours)
    python scripts/conformance_run.py incidents   # ring incidents of the evaluation, 12-192 honest players

Writes conformance_<part>.json next to the other result files.
"""
import importlib.util
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
TB = os.path.join(HERE, "..")
sys.path.insert(0, TB)
from aegis_testbed import conformance  # noqa: E402

conformance.enable_globally()


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + ".py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def part_stress():
    out = []
    small, big = load("stress"), load("stress_big")
    for mod, n, flaws, mid in ((small, 300, (), False), (small, 300, (), True),
                               (small, 300, ("sell_race", "auction_race"), False), (small, 300, ("sell_race", "auction_race"), True),
                               (small, 200, ("auction_race",), False), (small, 200, ("trade_toctou",), False),
                               (small, 200, ("mail_nonatomic",), False),
                               (big, 400, (), False), (big, 400, (), True), (big, 200, ("auction_race",), True)):
        before = len(conformance.REGISTRY)
        bad = 0
        for seed in range(n):
            fails, _ = mod.run(seed, list(flaws), mid)
            bad += bool(fails)
        mine = conformance.REGISTRY[before:]
        row = {"harness": mod.__name__, "seeds": n, "flaws": list(flaws), "midflag": mid, "failing_seeds": bad,
               "conformance_failures": sum(c.counts["failures"] for c in mine),
               "first": next((c.failures[0] for c in mine if c.failures), None)}
        print(row, flush=True)
        out.append(row)
    return out


def part_mc():
    from aegis_testbed.modelcheck import check, check_interleaved, check_triples
    FL = ("sell_race", "trade_toctou", "auction_race")
    out = []
    for name, fn in (("sequential_depth3", lambda: check(depth=3, stop_at_first=False)),
                     ("interleaved_prefix1", lambda: check_interleaved(prefix=1, recheck=True, stop_at_first=False)),
                     ("interleaved_prefix1_flawed", lambda: check_interleaved(prefix=1, stop_at_first=False, flaws=FL)),
                     ("triples", lambda: check_triples(stop_at_first=False)),
                     ("triples_flawed", lambda: check_triples(stop_at_first=False, flaws=FL))):
        before = len(conformance.REGISTRY)
        res = fn()
        mine = conformance.REGISTRY[before:]
        row = {"check": name, "cases": res.sequences, "counterexample": res.counterexample,
               "conformance_failures": sum(c.counts["failures"] for c in mine),
               "first": next((c.failures[0] for c in mine if c.failures), None)}
        print(row, flush=True)
        out.append(row)
        del conformance.REGISTRY[before:]  # keep memory flat; totals are accumulated below
        for c in mine:
            TOTAL.update(c.counts)
    return out


def part_mcfull():
    from collections import Counter
    from aegis_testbed.modelcheck import check, check_interleaved
    out = []
    for name, fn in (("interleaved_prefix2", lambda: check_interleaved(prefix=2, recheck=True, stop_at_first=False)),
                     ("sequential_depth4", lambda: check(depth=4, stop_at_first=False))):
        conformance.SHARED, conformance.SHARED_FAILURES = Counter(), []
        res = fn()
        row = {"check": name, "cases": res.sequences, "counterexample": res.counterexample,
               "conformance_failures": conformance.SHARED["failures"],
               "first": conformance.SHARED_FAILURES[0] if conformance.SHARED_FAILURES else None}
        print(row, dict(conformance.SHARED), flush=True)
        out.append(row)
        TOTAL.update(conformance.SHARED)
    conformance.SHARED = None
    return out


def part_incidents():
    from aegis_testbed.shadow_eval import run_incident
    out = []
    for honest, loc, runs in ((12, 0.0, 30), (48, 0.0, 30), (192, 0.9, 10)):
        before = len(conformance.REGISTRY)
        for s in range(runs):
            run_incident(s, honest=honest, bias=0.3, funnel=3, locality=loc, export=True, migrate=True)
        mine = conformance.REGISTRY[before:]
        row = {"honest": honest, "runs": runs, "conformance_failures": sum(c.counts["failures"] for c in mine),
               "first": next((c.failures[0] for c in mine if c.failures), None)}
        print(row, flush=True)
        out.append(row)
    return out


def lean():
    import shutil
    exe = shutil.which("lean") or os.path.join(os.path.expanduser("~"), ".elan", "bin", "lean.exe" if os.name == "nt" else "lean")
    return exe if os.path.exists(exe) else None


def start_verified_checker():
    """Pipe every logged transition into formal/Checker.lean (proved sound in Lean)."""
    import subprocess
    formal = os.path.join(TB, "..", "formal")
    exe = lean()
    if exe is None:
        print("lean not found: transitions are not checked by the verified checker", flush=True)
        return None
    native = os.path.join(formal, "checker.exe" if os.name == "nt" else "checker")
    if os.path.exists(native):
        cmd = [native]
    else:
        subprocess.run([exe, "-o", "Mirror.olean", "Mirror.lean"], cwd=formal, check=True, stdout=subprocess.DEVNULL)
        cmd = [exe, "--run", "Checker.lean"]
    proc = subprocess.Popen(cmd, cwd=formal, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True,
                            encoding="utf-8", env={**os.environ, "LEAN_PATH": formal})
    conformance.TRACE = proc.stdin
    return proc


def finish_verified_checker(proc):
    conformance.TRACE = None
    out, _ = proc.communicate()
    res = {}
    for line in out.splitlines():
        f = line.split()
        if f and f[0] == "transitions":
            res.update({f[i]: int(f[i + 1]) for i in range(0, len(f), 2)})
        elif f and f[0] == "kind":
            res[f[1]] = int(f[2])
        elif f and f[0] == "first_rejected":
            res["first_rejected"] = line.split(None, 1)[1]
    return res


if __name__ == "__main__":
    from collections import Counter
    TOTAL = Counter()
    part = sys.argv[1]
    seeded = "--seeded" in sys.argv  # exhaustive checks in which x holds value that exists only in S
    if seeded:
        from aegis_testbed import modelcheck
        modelcheck.SEED = True
    t = time.time()
    proc = start_verified_checker() if "--verified" in sys.argv else None
    rows = {"stress": part_stress, "mc": part_mc, "mcfull": part_mcfull, "incidents": part_incidents}[part]()
    for c in conformance.REGISTRY:
        TOTAL.update(c.counts)
    res = {"part": part, "rows": rows, "totals": dict(TOTAL), "seconds": round(time.time() - t)}
    if proc is not None:
        res["verified_checker"] = finish_verified_checker(proc)
        res["seconds"] = round(time.time() - t)
        print("verified checker", res["verified_checker"], flush=True)
    json.dump(res, open(os.path.join(TB, f"conformance_{part}{'_seeded' if seeded else ''}.json"), "w"), indent=1, default=str)
    print("totals", dict(TOTAL), "seconds", res["seconds"], flush=True)
