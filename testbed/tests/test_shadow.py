import random

import pytest

from aegis_testbed.oracle import audit
from aegis_testbed.sched import Scheduler
from aegis_testbed.shadow import ShadowRouter, compare_out_of_band, profile
from aegis_testbed.shadow_eval import ITEMS, R_FLAWS, _player, run_incident
from aegis_testbed.world import STORES, World


def _population(router, seed, n=10):
    rng = random.Random(seed)
    names = [f"p{i}" for i in range(n)]
    for i, cid in enumerate(names):
        router.call("admin", "create_char", "AB"[i % 2], cid, rng.randint(50, 300),
                    tuple(rng.choice(ITEMS) for _ in range(3)))
    return names


def _play(router, names, seed, actions=12):
    sched = Scheduler(seed=seed)
    failed = [0]
    for cid in names:
        sched.spawn(cid, _player(router, random.Random(f"{seed}/{cid}"), cid,
                                 [p for p in names if p != cid], set(), actions, failed))
    sched.run()


@pytest.mark.parametrize("seed", range(10))
def test_mirror_reproduces_real_world_exactly(seed):
    """With nobody shadowed, S must equal R store for store, ids included."""
    router = ShadowRouter(World(), R_FLAWS)
    names = _population(router, seed)
    router.fork()
    _play(router, names, seed)
    for name in STORES:
        assert getattr(router.S, name) == getattr(router.R, name), name
    assert router.stats["divergences"] == 0 and router.stats["mirrored"] > 0


@pytest.mark.parametrize("seed", range(10))
def test_honest_load_never_flags(seed):
    router = ShadowRouter(World(), R_FLAWS)
    names = _population(router, seed)
    _play(router, names, seed)
    assert router.flags == [] and router.S is None


@pytest.mark.parametrize("seed", range(5))
def test_flagged_account_is_frozen_in_the_real_world(seed):
    """After the flag, nothing p0 does reaches R; trades with p0 are refused,
    so p0's real profile and outgoing mail stay exactly as at the fork."""
    router = ShadowRouter(World(), R_FLAWS)
    names = _population(router, seed)
    router.flag("p0", ["manual"])
    frozen = profile(router.R, "p0")
    sent = {m for m, x in router.R.mail.items() if x.frm == "p0"}
    _play(router, names, seed)
    assert profile(router.R, "p0") == frozen
    assert {m for m, x in router.R.mail.items() if x.frm == "p0"} <= sent
    assert router.stats["shadow_requests"] > 0


@pytest.mark.parametrize("seed", range(20))
def test_incident_worlds_stay_sigma_valid(seed):
    res = run_incident(seed, "singleton")
    assert res.flagged and res.false_flags == 0
    assert res.audit_R == 0 and res.audit_S == 0


@pytest.mark.parametrize("seed", range(20))
def test_oracle_closure_is_undetectable_on_in_game_channels(seed):
    res = run_incident(seed, "oracle")
    assert res.flagged and not res.detected and res.collateral == 0


def test_singleton_closure_is_detected_by_confederates():
    detected = sum(run_incident(s, "singleton").detected for s in range(20))
    assert detected >= 18


def test_same_world_pairs_see_no_split():
    router = ShadowRouter(World(), R_FLAWS)
    _population(router, 0, n=4)
    router.flag("p0", ["manual"])
    router.shadowed.add("p1")
    assert compare_out_of_band(router, "p0", "p1") == []
    assert compare_out_of_band(router, "p2", "p3") == []
