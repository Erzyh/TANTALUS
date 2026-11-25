"""Run the TANTALUS Luanti prototype: real engine, real pipeworks bugs.

For every scenario, pipeworks version (the commit before the upstream fix and
the fix itself) and gate setting, build a fresh world whose worldmods hold
that pipeworks checkout plus the gate and the harness, run the headless
server, and collect <world>/results.json.

    python prototype/run_prototype.py            # everything
    python prototype/run_prototype.py g8         # one scenario
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
VENDOR = os.path.join(HERE, "vendor")
RUNTIME = os.path.join(HERE, "runtime")
LUANTI = os.path.join(RUNTIME, "luanti", "bin", "luanti.exe")
CONF = os.path.join(RUNTIME, "server.conf")

# upstream fix commits and the commit each fix was applied to (the buggy version)
CASES = {
    "g6": {"bug": "pipeworks PR #92", "buggy": "b6ae50b", "fixed": "ab0713d"},
    "g8": {"bug": "pipeworks PR #119", "buggy": "1577af7", "fixed": "1b79084"},
    "legit": {"bug": "legitimate chest use", "buggy": "1577af7", "fixed": "1b79084"},
    "bench": {"bug": "gate overhead", "buggy": "1b79084", "fixed": "1b79084"},
    "coalition": {"bug": "pipeworks PR #92 inside a ring incident", "buggy": "b6ae50b", "fixed": "b6ae50b"},
    "coalition_hops": {"bug": "bounded migration", "buggy": "b6ae50b", "fixed": "b6ae50b"},
    "coalition_scale": {"bug": "larger populations, with and without validation", "buggy": "b6ae50b",
                        "fixed": "b6ae50b"},
    "coalition_unique": {"bug": "unique (non-fungible) goods", "buggy": "b6ae50b", "fixed": "b6ae50b"},
}
# coalition mechanisms: (label, gate, shadow mode)
MECHANISMS = (("no gate", False, "off"), ("gate only (reject)", True, "off"),
              ("isolation", True, "isolation"), ("TANTALUS", True, "tantalus"))
DEPS = ("basic_materials", "xcompat", "fakelib")


def export_commit(repo: str, commit: str, dst: str) -> None:
    os.makedirs(dst, exist_ok=True)
    tar = subprocess.run(["git", "-C", repo, "archive", commit], capture_output=True, check=True).stdout
    subprocess.run(["tar", "-x", "-C", dst], input=tar, check=True)


def build_world(name: str, scenario: str, commit: str, gate: bool, extra: dict) -> str:
    world = os.path.join(RUNTIME, "worlds", name)
    shutil.rmtree(world, ignore_errors=True)
    mods = os.path.join(world, "worldmods")
    os.makedirs(mods)
    with open(os.path.join(world, "world.mt"), "w") as f:
        f.write("gameid = minetest_game\nbackend = sqlite3\nplayer_backend = sqlite3\n"
                "auth_backend = sqlite3\nmod_storage_backend = sqlite3\n")
    with open(os.path.join(world, "map_meta.txt"), "w") as f:
        f.write("mg_name = singlenode\n[end_of_params]\n")
    export_commit(os.path.join(VENDOR, "pipeworks"), commit, os.path.join(mods, "pipeworks"))
    for d in DEPS:
        shutil.copytree(os.path.join(VENDOR, d), os.path.join(mods, d), ignore=shutil.ignore_patterns(".git"))
    for d in ("tantalus_gate", "tantalus_shadow", "tantalus_harness"):
        shutil.copytree(os.path.join(HERE, "mods", d), os.path.join(mods, d))
    with open(os.path.join(world, "tantalus.conf"), "w") as f:
        f.write(f"scenario = {scenario}\ngate = {'on' if gate else 'off'}\n")
        for k, v in extra.items():
            f.write(f"{k} = {v}\n")
    return world


def run(name: str, scenario: str, commit: str, gate: bool, extra: dict | None = None) -> dict:
    world = build_world(name, scenario, commit, gate, extra or {})
    log = os.path.join(world, "server.log")
    subprocess.run([LUANTI, "--server", "--world", world, "--config", CONF, "--logfile", log, "--quiet"],
                   timeout=300, capture_output=True)
    res_path = os.path.join(world, "results.json")
    if not os.path.exists(res_path):
        errs = [l for l in open(log, encoding="utf-8", errors="replace") if "ERROR" in l][:8]
        return {"scenario": scenario, "commit": commit, "gate": gate, "failed": True, "log_errors": errs}
    r = json.load(open(res_path))
    r.update({"commit": commit, "gate": gate})
    return r


def main(which: list[str]) -> list[dict]:
    rows = []
    for scen in which:
        c = CASES[scen]
        if scen == "coalition_unique":
            for honest in (48, 192):
                for validate in (0, 1):
                    r = run(f"coal_unique_{honest}_v{validate}", "coalition", c["buggy"], True,
                            {"shadow": "tantalus", "honest": honest, "seeds": 20, "rounds": 30, "bias": 60,
                             "locality": 90, "validate": validate, "unique": 1})
                    r.update({"scenario": "coalition_unique", "honest": honest, "locality": 90,
                              "mechanism": "TANTALUS" if validate else "TANTALUS, per-object rule"})
                    rows.append(r)
            continue
        if scen == "coalition_scale":
            for honest in (192, 384):
                for locality in (0, 90):
                    for validate in (0, 1):
                        r = run(f"coal_scale_{honest}_l{locality}_v{validate}", "coalition", c["buggy"], True,
                                {"shadow": "tantalus", "honest": honest, "seeds": 20, "rounds": 30, "bias": 60,
                                 "locality": locality, "validate": validate})
                        r.update({"scenario": "coalition_scale", "honest": honest, "locality": locality,
                                  "mechanism": "TANTALUS" if validate else "TANTALUS, per-object rule"})
                        rows.append(r)
                r = run(f"coal_scale_{honest}_iso", "coalition", c["buggy"], True,
                        {"shadow": "isolation", "honest": honest, "seeds": 20, "rounds": 30, "bias": 60,
                         "locality": 90})
                r.update({"scenario": "coalition_scale", "honest": honest, "locality": 90, "mechanism": "isolation"})
                rows.append(r)
            continue
        if scen == "coalition_hops":
            for honest in (12, 48):
                for h in (1, 2):
                    r = run(f"coal_hops{h}_{honest}", "coalition", CASES["coalition"]["buggy"], True,
                            {"shadow": "tantalus", "hops": h, "honest": honest, "seeds": 20, "rounds": 30,
                             "bias": 60, "locality": 90})
                    r.update({"scenario": "coalition_hops", "mechanism": f"TANTALUS h={h}", "honest": honest,
                              "locality": 90})
                    rows.append(r)
            continue
        if scen == "coalition":
            for locality in (0, 90):  # 0: every player uses random shared chests; 90: mostly its own
                for honest in (12, 48):
                    for label, gate, mode in MECHANISMS:
                        name = f"coal_{mode}_{'on' if gate else 'off'}_{honest}_l{locality}"
                        r = run(name, "coalition", c["buggy"], gate,
                                {"shadow": mode, "honest": honest, "seeds": 20, "rounds": 30, "bias": 60,
                                 "locality": locality})
                        r.update({"mechanism": label, "honest": honest, "locality": locality})
                        rows.append(r)
            continue
        if scen == "bench":
            for gate in (False, True):
                rows.append(run(f"bench_{'on' if gate else 'off'}", "bench", c["fixed"], gate, {"n": 20000}))
            continue
        for version in ("buggy", "fixed"):
            for gate in (False, True):
                r = run(f"{scen}_{version}_{'on' if gate else 'off'}", scen, c[version], gate)
                r.update({"version": version, "bug": c["bug"]})
                rows.append(r)
    return rows


if __name__ == "__main__":
    which = sys.argv[1:] or ["g6", "g8", "legit", "bench"]
    rows = main(which)
    out = os.path.join(HERE, "prototype_results.json")
    old = json.load(open(out)) if os.path.exists(out) else []
    keep = [r for r in old if r.get("scenario") not in which]
    json.dump(keep + rows, open(out, "w"), indent=1)
    for r in rows:
        if r.get("scenario") in ("coalition", "coalition_hops", "coalition_scale", "coalition_unique"):
            print(r.get("mechanism"), r.get("honest"), "loc", r.get("locality"), r.get("summary"), r.get("errors") or r.get("log_errors") or "")
            continue
        print({k: r.get(k) for k in ("scenario", "version", "commit", "gate", "duplicated", "units_before",
                                     "units_after", "rejects", "flagged", "failed", "errors", "log_errors",
                                     "swap_us", "allow_take_us", "node_final")})
