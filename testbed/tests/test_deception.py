import pytest

from aegis_testbed.deception import DeceptionGate, honeytokens
from aegis_testbed.deception_eval import compare
from aegis_testbed.economy import Economy
from aegis_testbed.gate import SigmaGate
from aegis_testbed.oracle import audit
from aegis_testbed.scenarios import BY_KEY, run_scenario
from aegis_testbed.shadow_eval import run_incident
from aegis_testbed.world import GateReject, World

FAKEABLE = ("E1", "E2", "E3", "E5", "E6")  # violate only repairable constraints
OBSERVABLE = ("E4", "E7")  # character on two shards / balance out of range


@pytest.mark.parametrize("key", FAKEABLE)
def test_fake_success_is_observationally_identical(key):
    r = compare(BY_KEY[key])
    assert r["exploit_fired"] and r["deceive_matches"] and not r["strict_matches"]
    assert r["deceive_audit"] == 0 and r["honeytokens"] > 0


@pytest.mark.parametrize("key", FAKEABLE)
def test_fake_success_holds_under_random_interleavings(key):
    for seed in range(40):
        r = compare(BY_KEY[key], seed=seed)
        assert r["deceive_matches"] and r["deceive_audit"] == 0, seed


@pytest.mark.parametrize("key", OBSERVABLE)
def test_observable_violations_cannot_be_faked(key):
    r = compare(BY_KEY[key])
    assert r["exploit_fired"] and not r["deceive_matches"] and r["refused"] > 0
    assert r["deceive_audit"] == 0 and r["honeytokens"] == 0


def test_real_gate_rejects_honeytoken_mints():
    w = World(gate=SigmaGate())
    econ = Economy(w)
    econ.create_char("A", "a")
    with pytest.raises(GateReject, match="legit_source"):
        with w.txn():
            iid = w.mint_item("sword", "honeytoken")
            w.add_item("A", "a", iid)


def test_deception_only_when_world_is_deceiving():
    out = run_scenario(BY_KEY["E2"], vulnerable=True, make_gate=DeceptionGate, deceive=False)
    assert isinstance(out.run.errors.get("sell2"), GateReject)
    assert honeytokens(out.world) == 0 and audit(out.world) == []


@pytest.mark.parametrize("seed", range(10))
def test_attacker_retry_in_shadow_is_paid_twice_and_unseen(seed):
    r = run_incident(seed, "oracle")
    assert r.flagged and r.retry_paid_twice == 1 and r.shadow_repairs > 0
    assert not r.detected and r.audit_S == 0 and r.audit_R == 0
