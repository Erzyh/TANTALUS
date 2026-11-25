"""Admission of the first violation, execution in step in both worlds, commits in both
worlds, and equality of the contained world's transcript with the unmonitored server's."""

import pytest

from aegis_testbed import equiv
from aegis_testbed.oracle import audit
from aegis_testbed.sched import drive
from aegis_testbed.shadow import ShadowRouter, v_profile
from aegis_testbed.shadow_eval import R_FLAWS, _double_sell, run_incident
from aegis_testbed.world import World

FULL = {"policy": "singleton", "export": True, "migrate": True}


def _router(**kw):
    r = ShadowRouter(World(), R_FLAWS, export=True, migrate=True, **kw)
    for cid, gold in (("x", 100), ("a", 100), ("b", 100)):
        r.call("admin", "create_char", "A", cid, gold, ("sword",))
    return r


def test_first_violation_is_admitted_in_the_shadow():
    r = _router()
    item = sorted(r.R.char("A", "x").items)[0]
    assert drive(_double_sell(r, "x", item)) == [True, True]   # no failed attempt
    assert "x" in r.shadowed and r.stats["admitted"] == 1
    assert not audit(r.R) and not audit(r.S)                    # R never held the duplicate
    assert r.R.char("A", "x").gold < r.S.char("A", "x").gold


def test_null_world_is_the_unmonitored_server():
    r = _router(control=True)
    item = sorted(r.R.char("A", "x").items)[0]
    assert drive(_double_sell(r, "x", item)) == [True, True]
    assert r.S is None and audit(r.R)                           # the duplicate is real


def test_contained_request_that_R_reproduces_commits_in_both_worlds():
    r = _router()
    drive(_double_sell(r, "x", sorted(r.R.char("A", "x").items)[0]))
    real = r.R.char("A", "x").gold
    drive(r.request("x", "mail_send", "A", "x", "a", (), real))          # paid from the real balance
    assert "a" not in r.shadowed and r.stats["dual_commits"] == 1
    assert r.mirror_diff() == set()
    drive(r.request("x", "mail_send", "A", "x", "b", (), 1))             # only the shadow can pay this
    assert "b" in r.shadowed and "a" not in r.shadowed
    assert r.mirror_diff() == set() and not audit(r.R)


def test_reader_in_R_sees_the_contained_account_as_in_S():
    r = _router()
    drive(_double_sell(r, "x", sorted(r.R.char("A", "x").items)[0]))
    assert v_profile(r, "a", "x") == v_profile(r, "x", "x")


def test_copies_of_one_identifier_meet_in_a_bag_as_on_the_unmonitored_server():
    """A duplicated identifier is one entry of a bag on the flawed server, so the honeytoken
    that stands for the duplicate merges with the original when both reach one bag."""
    from aegis_testbed.shadow_eval import race
    out = {}
    for control in (True, False):
        r = ShadowRouter(World(), ("trade_toctou",), export=True, migrate=True, control=control)
        r.call("admin", "create_char", "A", "x", 0, ("sword",))
        r.call("admin", "create_char", "A", "y", 0, ())
        r.call("admin", "create_char", "A", "z", 0, ())
        item = sorted(r.R.char("A", "x").items)[0]
        # two trades of one item fired back to back: both partners end up holding it
        drive(race(r.request("x", "trade_simple", "A", "x", "y", (item,), 0),
                   r.request("x", "trade_simple", "A", "x", "z", (item,), 0)))
        wy, wz = r.world_of("y"), r.world_of("z")
        assert len(wy.char("A", "y").items) == 1 and len(wz.char("A", "z").items) == 1
        copy = sorted(wz.char("A", "z").items)[0]
        drive(r.request("z", "mail_send", "A", "z", "y", (copy,), 0))
        mid = sorted(m for m, x in r.world_of("y").mail.items() if x.to == "y")[0]
        drive(r.request("y", "mail_claim", "y", mid))
        out[control] = v_profile(r, "y", "y")
    assert out[True] == out[False]


@pytest.mark.parametrize("canary", (False, True))
def test_transcript_equals_the_null_world(canary):
    for seed in range(4):
        x = equiv._pair(seed, canary, honest=12, pre=20, post=10, bias=0.3, funnel=1 if canary else 3)
        assert x["same_requests"] and x["same_views"] and x["same_final"] and x["same_canary"], (seed, x)
        assert x["audit_R"] == 0 and x["null_audit"] > 0


def test_incident_is_undetected_and_real_world_stays_valid():
    for seed in range(6):
        r = run_incident(seed, honest=12, pre=20, bias=0.3, funnel=3, audit_mirror=True, **FULL)
        assert r.flagged and not r.extra["live_detected"] and r.audit_R == 0 and r.audit_S == 0
        assert not r.extra["mirror_violations"]
