import ast
import pathlib

import pytest

from aegis_testbed.economy import FLAWS
from aegis_testbed.gate import SigmaGate
from aegis_testbed.scenarios import BY_KEY, SCENARIOS, fuzz, run_scenario
from aegis_testbed.workload import run_workload
from aegis_testbed.world import GateReject

PKG = pathlib.Path(__file__).resolve().parents[1] / "aegis_testbed"
ALL = frozenset(FLAWS) - {"partial_rollback"}


def _imports(module: str) -> set[str]:
    tree = ast.parse((PKG / f"{module}.py").read_text(encoding="utf-8"))
    out = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.ImportFrom):
            out.add((node.module or "").split(".")[-1])
        elif isinstance(node, ast.Import):
            out.update(a.name.split(".")[-1] for a in node.names)
    return out


def test_gate_and_oracle_are_independent():
    assert not _imports("gate") & {"oracle", "economy", "scenarios", "workload", "sched"}
    assert "gate" not in _imports("oracle")


@pytest.mark.parametrize("sc", SCENARIOS, ids=lambda s: s.key)
def test_gate_blocks_scripted_exploit_on_flawed_service(sc):
    out = run_scenario(sc, vulnerable=True, make_gate=SigmaGate)
    assert out.violations == [], out.run.trace
    assert out.gate_rejects > 0


@pytest.mark.parametrize("sc", SCENARIOS, ids=lambda s: s.key)
def test_gate_blocks_exploit_under_random_interleavings(sc):
    flagged, _ = fuzz(sc, vulnerable=True, seeds=60, make_gate=SigmaGate)
    assert not any(flagged)


@pytest.mark.parametrize("sc", SCENARIOS, ids=lambda s: s.key)
def test_gate_admits_patched_services(sc):
    flagged, rejects = fuzz(sc, vulnerable=False, seeds=60, make_gate=SigmaGate)
    assert not any(flagged) and not any(rejects)


def test_gate_refuses_inconsistent_restore():
    out = run_scenario(BY_KEY["E8"], vulnerable=True, make_gate=SigmaGate)
    assert isinstance(out.run.errors.get("server"), GateReject)
    assert out.violations == []


def test_honest_workload_patched_never_rejected():
    for seed in range(20):
        r = run_workload(seed=seed, make_gate=SigmaGate)
        assert r.violations == [] and r.gate_rejects == 0 and r.errors == 0


@pytest.mark.parametrize("flaw", sorted(ALL) + ["all"])
def test_gate_keeps_flawed_workload_clean(flaw):
    flaws = ALL if flaw == "all" else {flaw}
    for seed in range(15):
        r = run_workload(flaws, seed=seed, make_gate=SigmaGate)
        assert r.violations == [], (seed, r.violations)


class _Differential:
    """Runs the incremental and full gates side by side; records disagreements."""

    def __init__(self):
        self.inc, self.full = SigmaGate(True), SigmaGate(False)
        self.mismatches: list = []

    def bind(self, world):
        self.inc.bind(world)
        self.full.bind(world)

    def recheck(self, world):
        a, b = self.inc.recheck(world), self.full.recheck(world)
        if bool(a) != bool(b):
            self.mismatches.append(("recheck", a, b))
        return a

    def check(self, world, ops):
        a, b = self.inc.check(world, ops), self.full.check(world, ops)
        names = lambda v: {m.split(":")[0] for m in v}
        if names(a) != names(b):
            self.mismatches.append((ops, a, b))
        return a


def test_incremental_gate_matches_full_rescan():
    total = 0
    for seed in range(15):
        d = _Differential()
        run_workload(ALL, seed=seed, make_gate=lambda: d)
        assert d.mismatches == [], d.mismatches[:3]
        total += d.inc.stats["checks"]
    assert total > 500
    for sc in SCENARIOS:
        for seed in range(20):
            d = _Differential()
            run_scenario(sc, vulnerable=True, seed=seed, crash_prob=0.3, make_gate=lambda: d)
            assert d.mismatches == [], (sc.key, d.mismatches[:3])
