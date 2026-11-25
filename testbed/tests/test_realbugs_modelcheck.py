"""Real dupe bugs replayed as patterns, and the bounded model check of Theorem 17."""

import pytest

from aegis_testbed.baselines import SqlConstraintGate
from aegis_testbed.gate import SigmaGate
from aegis_testbed.modelcheck import check
from aegis_testbed.realbugs import REAL_BUGS, run_real_bug

SIGMA_VALID = {"G3"}  # faucet abuse: every step is ledgered


@pytest.mark.parametrize("bug", REAL_BUGS, ids=lambda b: b.key)
def test_real_bug_reproduces_and_fix_is_clean(bug):
    assert run_real_bug(bug, buggy=False)["violations"] == []
    if bug.key in SIGMA_VALID:
        assert run_real_bug(bug, buggy=True)["gems"] > run_real_bug(bug, buggy=False)["gems"]
    else:
        assert run_real_bug(bug, buggy=True)["violations"]


@pytest.mark.parametrize("bug", REAL_BUGS, ids=lambda b: b.key)
def test_gate_blocks_real_bug_without_new_constraints(bug):
    gated = run_real_bug(bug, buggy=True, make_gate=SigmaGate)
    assert gated["violations"] == []
    assert bool(gated["gate_rejects"]) == (bug.key not in SIGMA_VALID)
    assert run_real_bug(bug, buggy=False, make_gate=SigmaGate)["gate_rejects"] == []


def test_sql_constraints_miss_conservation_and_resurrection():
    missed = {b.key for b in REAL_BUGS if run_real_bug(b, True, SqlConstraintGate)["violations"]}
    assert missed == {"G1", "G5"}


def test_model_check_depth2_export_migrate_holds():
    r = check(2)
    assert r.counterexample is None and r.states > 3000


def test_model_check_finds_counterexamples_without_mechanism():
    assert check(2, migrate=False).counterexample is not None
    assert check(2, export=False, migrate=False).counterexample is not None


def test_interleaved_pairs_clean_with_recheck_and_fail_without():
    from aegis_testbed.modelcheck import check_interleaved
    assert check_interleaved(prefix=0, recheck=True, stop_at_first=False).counterexample is None
    assert check_interleaved(prefix=0, recheck=False).counterexample is not None
