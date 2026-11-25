"""The conformance checker (router transitions are steps of the Lean model) passes
on the real router and catches a router whose validation or migration is broken."""
import importlib.util
import os
from collections import Counter

from aegis_testbed import conformance
from aegis_testbed.shadow import ShadowRouter

HERE = os.path.dirname(os.path.abspath(__file__))


def _stress():
    spec = importlib.util.spec_from_file_location("stress", os.path.join(HERE, "..", "scripts", "stress.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _run(monkeypatch, seeds=range(12), **broken):
    made = []
    init = ShadowRouter.__init__

    def patched(self, *a, **k):
        init(self, *a, **k)
        for name, fn in broken.items():
            setattr(self, name, fn.__get__(self))
            if name == "_validate":  # the precommit hook of R was bound before the patch
                self.R.precommit = getattr(self, name)
        made.append(conformance.Conformance(self))

    monkeypatch.setattr(ShadowRouter, "__init__", patched)
    stress = _stress()
    for seed in seeds:
        stress.run(seed, ["sell_race", "auction_race"], seed % 2 == 0)
    total = Counter()
    for c in made:
        total.update(c.counts)
    return total, [f for c in made for f in c.failures]


def test_router_conforms_to_the_model(monkeypatch):
    total, failures = _run(monkeypatch)
    assert failures == []
    assert total["both_steps"] > 50 and total["shadow_steps"] > 5 and total["diverged_requests"] > 0
    assert total["outcomes_checked"] > 50 and total["read_checks"] > 50


def test_checker_catches_validation_that_always_passes(monkeypatch):
    total, failures = _run(monkeypatch, _validate=lambda self, scope, ops: self._twin_committed.add(scope))
    assert any(f[0].startswith("invariant broken") for f in failures)


def test_checker_catches_missing_migration(monkeypatch):
    total, failures = _run(monkeypatch, join=lambda self, cid, depth: None)
    assert failures


def test_checker_catches_a_wrong_outcome(monkeypatch):
    def forged(self, rid, caller, method, args):
        res = yield from ShadowRouter._twin_route(self, rid, caller, method, args)
        self._twin_reply[rid] = res
        return ("forged", res)

    total, failures = _run(monkeypatch, _twin_route=forged)
    assert any(f[0].startswith("caller received another outcome") for f in failures)


def test_repairs_keep_the_projection_and_the_hidden_invariants(monkeypatch):
    total, failures = _run(monkeypatch, seeds=range(40))
    assert failures == []
    assert total["repairs_checked"] > 0 and total["repaired_states_audited"] > 0


def test_checker_catches_a_repair_that_changes_what_players_see(monkeypatch):
    from aegis_testbed import deception

    real = deception.DeceptionGate.repair

    def bad(self, world, violations):
        done = real(self, world, violations)
        if done:
            shard, cid = next((s, c) for s, chars in world.shards.items() for c in chars)
            world.set_gold(shard, cid, world.char(shard, cid).gold + 1)
        return done

    monkeypatch.setattr(deception.DeceptionGate, "repair", bad)
    total, failures = _run(monkeypatch, seeds=range(40))
    assert any(f[0] == "a repair changed the projection" for f in failures)


# ---------------------------------------------------------------------------
# The verified checker (formal/Checker.lean): the guards of the model's steps
# are decided by functions that Lean proves sound.

def _lean():
    import shutil
    exe = shutil.which("lean") or os.path.join(os.path.expanduser("~"), ".elan", "bin",
                                               "lean.exe" if os.name == "nt" else "lean")
    return exe if os.path.exists(exe) else None


def _verified(monkeypatch, **broken):
    import io
    import subprocess

    import pytest
    exe = _lean()
    if exe is None:
        pytest.skip("lean is not installed")
    formal = os.path.join(HERE, "..", "..", "formal")
    src, olean = os.path.join(formal, "Mirror.lean"), os.path.join(formal, "Mirror.olean")
    if not os.path.exists(olean) or os.path.getmtime(olean) < os.path.getmtime(src):
        subprocess.run([exe, "-o", "Mirror.olean", "Mirror.lean"], cwd=formal, check=True, stdout=subprocess.DEVNULL)
    sink = io.StringIO()
    monkeypatch.setattr(conformance, "TRACE", sink)
    _run(monkeypatch, **broken)
    out = subprocess.run([exe, "--run", "Checker.lean"], cwd=formal, input=sink.getvalue(), capture_output=True,
                         text=True, encoding="utf-8", env={**os.environ, "LEAN_PATH": formal}).stdout
    f = next(line for line in out.splitlines() if line.startswith("transitions")).split()
    return {f[i]: int(f[i + 1]) for i in range(0, len(f), 2)}


def test_verified_checker_accepts_every_transition_of_the_router(monkeypatch):
    res = _verified(monkeypatch)
    assert res["transitions"] > 100 and res["rejected"] == 0 and res["malformed"] == 0


def test_verified_checker_rejects_validation_that_always_passes(monkeypatch):
    assert _verified(monkeypatch, _validate=lambda self, scope, ops: self._twin_committed.add(scope))["rejected"] > 0


def test_verified_checker_rejects_missing_migration(monkeypatch):
    assert _verified(monkeypatch, join=lambda self, cid, depth: None)["rejected"] > 0


def test_verified_checker_accepts_commits_in_both_worlds(monkeypatch):
    """Requests that run in both worlds are `both` steps of the model, decided by proved code."""
    import io
    import subprocess

    import pytest
    exe = _lean()
    if exe is None:
        pytest.skip("lean is not installed")
    formal = os.path.join(HERE, "..", "..", "formal")
    sink = io.StringIO()
    monkeypatch.setattr(conformance, "TRACE", sink)
    _run(monkeypatch)
    out = subprocess.run([exe, "--run", "Checker.lean"], cwd=formal, input=sink.getvalue(), capture_output=True,
                         text=True, encoding="utf-8", env={**os.environ, "LEAN_PATH": formal}).stdout
    kinds = dict(line.split()[1:3] for line in out.splitlines() if line.startswith("kind "))
    assert int(kinds.get("both", 0)) > 50 and int(kinds.get("shadow", 0)) > 5
