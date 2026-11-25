import ast
import pathlib

import pytest

from aegis_testbed import FLAWS, Economy, World, audit, drive
from aegis_testbed.oracle import kinds
from aegis_testbed.scenarios import SCENARIOS, fuzz_rate, run_scenario
from aegis_testbed.sched import Scheduler
from aegis_testbed.workload import run_workload
from aegis_testbed.world import GateReject, Mail

PKG = pathlib.Path(__file__).resolve().parents[1] / "aegis_testbed"


def test_every_flaw_has_a_scenario():
    assert {s.flaw for s in SCENARIOS} == set(FLAWS)


@pytest.mark.parametrize("sc", SCENARIOS, ids=lambda s: s.key)
def test_scripted_exploit_fires_on_vulnerable(sc):
    out = run_scenario(sc, vulnerable=True)
    assert sc.expect <= kinds(out.violations), out.run.trace


@pytest.mark.parametrize("sc", SCENARIOS, ids=lambda s: s.key)
def test_scripted_exploit_blocked_on_patched(sc):
    out = run_scenario(sc, vulnerable=False)
    assert out.violations == [], out.run.trace


@pytest.mark.parametrize("sc", SCENARIOS, ids=lambda s: s.key)
def test_patched_survives_random_interleavings_and_crashes(sc):
    assert fuzz_rate(sc, vulnerable=False, seeds=60) == 0


def test_benign_workload_patched_is_clean():
    for seed in range(25):
        res = run_workload(seed=seed)
        assert res.violations == [], (seed, res.violations)
        assert res.errors == 0


def test_scheduler_is_deterministic():
    def trace(seed):
        sc = SCENARIOS[4]
        return run_scenario(sc, vulnerable=True, seed=seed).run.trace

    assert trace(7) == trace(7)


def test_oracle_positive_controls():
    w = World()
    econ = Economy(w)
    (sword,) = econ.create_char("A", "alice", gold=10, items=("sword",))
    econ.create_char("A", "bob")
    assert audit(w) == []
    with w.txn():
        w.add_item("A", "bob", sword)  # duplicate
        w.set_gold("A", "bob", 5)  # gold from nowhere
        w.put_mail(Mail("bob", "x", ("i999",), 0))  # forged
    assert {"item_duplicated", "gold_conservation", "item_forged"} <= kinds(audit(w))


def test_oracle_is_independent_of_services():
    tree = ast.parse((PKG / "oracle.py").read_text(encoding="utf-8"))
    imported = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.ImportFrom):
            imported.add(node.module or "")
        elif isinstance(node, ast.Import):
            imported.update(a.name for a in node.names)
    assert not any(m.split(".")[-1] in {"economy", "scenarios", "workload", "sched"} for m in imported)


def test_gate_can_veto_and_rolls_back():
    class DenyItemMoves:
        def check(self, world, ops):
            return ["no item moves"] if any(op[0] == "add_item" for op in ops) else []

    w = World()
    econ = Economy(w)
    (sword,) = econ.create_char("A", "alice", items=("sword",))
    econ.create_char("A", "bob")
    w.gate = DenyItemMoves()
    with pytest.raises(GateReject):
        drive(econ.mail_claim("bob", drive(econ.mail_send("A", "alice", "bob", items=(sword,)))))
    assert audit(w) == []
    assert any(sword in m.items for m in w.mail.values())  # claim rolled back, mail kept


def test_crash_leaves_committed_prefix():
    w = World()
    econ = Economy(w, flaws={"transfer_nonatomic"})
    econ.create_char("A", "alice")
    s = Scheduler(script=["x", "x", "!x"])
    s.spawn("x", econ.transfer_char("alice", "A", "B"))
    r = s.run()
    assert r.crashed == ["x"]
    assert w.char("A", "alice") and w.char("B", "alice")
