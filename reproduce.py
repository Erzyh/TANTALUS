"""Reproduce every result of the TANTALUS paper that needs no paid API.

    python reproduce.py            # testbed sweeps, model checks (short), engine prototype
    python reproduce.py --full     # also the long exhaustive checks (several hours)
    python reproduce.py --paid     # also re-ask the language-model runs (needs API keys; costs money)

Every step writes its JSON next to the code that produced it.
"""

from __future__ import annotations

import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.abspath(__file__))
TB = os.path.join(ROOT, "testbed")
PY = sys.executable


def step(title: str, args: list[str], cwd: str) -> None:
    print(f"\n=== {title}", flush=True)
    env = dict(os.environ, PYTHONPATH=cwd + os.pathsep + os.environ.get("PYTHONPATH", ""))
    subprocess.run(args, cwd=cwd, check=True, env=env)


def main(full: bool, paid: bool) -> None:
    step("unit tests (290)", [PY, "-m", "pytest", "-q", "tests"], TB)
    import shutil
    lean = shutil.which("lean") or os.path.join(os.path.expanduser("~"), ".elan", "bin", "lean.exe")
    if os.path.exists(lean):
        formal = os.path.join(ROOT, "formal")
        os.environ["LEAN_PATH"] = formal
        step("machine-checked mirror lemma and realizability (Lean 4)", [lean, "-o", "Mirror.olean", "Mirror.lean"], formal)
        step("machine-checked deceptive repair: existence, impossibility, locality (Lean 4)", [lean, "Repair.lean"], formal)
        step("machine-checked: services cannot depend on hidden identifiers (Lean 4)", [lean, "Services.lean"], formal)
        step("machine-checked soundness of the run-time checker (Lean 4)", [lean, "Checker.lean"], formal)
        step("machine-checked schedule coupling (Lean 4)", [lean, "Coupling.lean"], formal)
    else:
        print("\n=== Lean 4 not found: skipping formal/*.lean (install with elan)", flush=True)
    step("conformance to the Lean model: randomized search", [PY, os.path.join("scripts", "conformance_run.py"), "stress", "--verified"], TB)
    step("conformance to the Lean model: ring incidents", [PY, os.path.join("scripts", "conformance_run.py"), "incidents", "--verified"], TB)
    if full:
        step("conformance to the Lean model: exhaustive checks", [PY, os.path.join("scripts", "conformance_run.py"), "mc", "--verified"], TB)
        step("conformance to the Lean model: largest bound", [PY, os.path.join("scripts", "conformance_run.py"), "mcfull", "--verified"], TB)
        step("conformance to the Lean model: exhaustive checks, shadow-only value", [PY, os.path.join("scripts", "conformance_run.py"), "mc", "--verified", "--seeded"], TB)
        step("conformance to the Lean model: largest bound, shadow-only value", [PY, os.path.join("scripts", "conformance_run.py"), "mcfull", "--verified", "--seeded"], TB)
    step("testbed sweeps and real-transfer replay", [PY, os.path.join("scripts", "rerun_sweeps.py")], TB)
    step("paired incidents, racing probes, claw-back and spray", [PY, "-m", "aegis_testbed.equiv"], TB)
    step("claw-back in long incidents", [PY, os.path.join("scripts", "clawback_long.py")], TB)
    step("closing an incident on the size of C", [PY, os.path.join("scripts", "autoclose.py")], TB)
    step("paired incidents on 1,000 further seeds per cell", [PY, os.path.join("scripts", "wide_pairs.py")], TB)
    step("exhaustive checks", [PY, os.path.join("scripts", "rerun_mc.py")] + (["full"] if full else []), TB)
    step("exhaustive checks, shadow-only value", [PY, os.path.join("scripts", "rerun_mc.py"), "seeded"], TB)
    step("real engine: Luanti prototype (Tables III-IV)", [PY, os.path.join("prototype", "run_prototype.py"),
                                                           "g6", "g8", "legit", "bench", "coalition", "coalition_hops", "coalition_scale", "coalition_unique"], ROOT)
    if paid:
        llm = ("from aegis_testbed.llm_eval import run\n"
               "M=('gpt-6.1-terra','claude-sonnet-5-5','claude-opus-5-5','gpt-6-astra')\n"
               "run(seeds=120, models=M, out_path='llm_eval_paid.json', workers=8)\n"
               "from aegis_testbed import agent_eval; agent_eval.run(seeds=30)\n")
        # the paper's language-model tables were made with the earlier rule; this asks the models about the current one
        step("language-model distinguishers (paid)", [PY, "-c", llm], TB)


if __name__ == "__main__":
    main("--full" in sys.argv, "--paid" in sys.argv)
