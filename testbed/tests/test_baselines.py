from aegis_testbed.baselines import SqlConstraintGate, sigma_valid_abuse
from aegis_testbed.scenarios import BY_KEY, run_scenario
from aegis_testbed.shadow_eval import run_incident
from aegis_testbed.shadow import affinity_closure


def test_sql_constraints_catch_only_single_table_classes():
    caught = {k for k in BY_KEY if not run_scenario(BY_KEY[k], vulnerable=True,
                                                    make_gate=SqlConstraintGate).violations}
    assert caught == {"E2", "E5", "E7"}


def test_sigma_valid_abuse_passes_the_gate():
    for row in sigma_valid_abuse():
        assert row["gate_rejects"] == 0 and row["oracle_violations"] == 0 and row["transactions"] > 0


def test_affinity_closure_runs_and_contains_attacker():
    r = run_incident(0, affinity_closure(0.15), pre=20)
    assert r.flagged and r.ring_recall >= 0.25
