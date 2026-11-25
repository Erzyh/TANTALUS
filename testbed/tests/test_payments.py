"""Second domain: payments ledger with a double-refund race (same router, gate, mechanism)."""

import pytest

from aegis_testbed.gate import SigmaGate
from aegis_testbed.payments import Payments, run_payment_incident
from aegis_testbed.oracle import audit, kinds
from aegis_testbed.sched import Scheduler, drive
from aegis_testbed.shadow_eval import race
from aegis_testbed.world import World


def _double_refund(gate):
    w = World(("A",), gate=gate)
    p = Payments(w, {"refund_race"})
    p.create_char("A", "c", 100)
    p.create_char("A", "m", 1000)
    oid = drive(p.pay("A", "c", "m", 40))
    s = Scheduler()
    s.spawn("r", race(p.refund("A", "c", "m", oid), p.refund("A", "c", "m", oid)))
    s.run()
    return w


def test_double_refund_breaks_sink_once_without_gate():
    assert "item_sunk_twice" in kinds(audit(_double_refund(None)))


def test_gate_blocks_double_refund_with_no_payment_constraint():
    w = _double_refund(SigmaGate())
    assert audit(w) == [] and w.gate.rejects == 1


@pytest.mark.parametrize("seed", range(6))
def test_cheater_pool_detected_export_migrate_not(seed):
    assert run_payment_incident(seed)["live_detected"]
    r = run_payment_incident(seed, export=True, migrate=True)
    assert r["flagged"] and not r["live_detected"] and r["audit_R"] == 0 and r["audit_S"] == 0
    assert r["merchants_moved"] == 0  # writes to unobservable merchant state move no one


def test_tost_auc_equivalence():
    import random
    from aegis_testbed.llm_eval import tost_auc
    r = random.Random(1)
    same = tost_auc([r.random() for _ in range(300)], [r.random() for _ in range(300)])
    assert same["equivalent"]
    apart = tost_auc([r.random() * 0.5 for _ in range(100)], [0.5 + r.random() * 0.5 for _ in range(100)])
    assert not apart["equivalent"] and apart["auc"] > 0.9


def test_oracle_negation_not_a_count_claim():
    from aegis_testbed.chat_eval import oracle_check
    from aegis_testbed.economy import Economy
    from aegis_testbed.world import World
    w = World(); e = Economy(w)
    e.create_char("A", "h", gold=10, items=("sword",))
    assert oracle_check(w, "h", "x", "I don't have a gem.") == []
    assert oracle_check(w, "h", "x", "I don't have a sword.") == ["denies sword"]
    assert oracle_check(w, "h", "x", "I have a gem.") == ["gem 1 != 0"]
