"""Collateral levers: mail delay defers migration to delivery; circles and
population keep the guarantee; the trace replay keeps the invariant."""
from aegis_testbed.economy import Economy
from aegis_testbed.sched import drive
from aegis_testbed.shadow import ShadowRouter
from aegis_testbed.shadow_eval import run_incident
from aegis_testbed.world import World


class Delayed(Economy):
    mail_delay = 5


def test_mail_delay_defers_migration_until_delivery():
    r = ShadowRouter(World(), (), economy=Delayed, export=True, migrate=True, audit_mirror=True, dual=False)
    for c in ("x", "y", "z"):
        r.call("admin", "create_char", "A", c, 50, ())
    r.flag("x", ["t"])
    drive(r.request("x", "mail_send", "A", "x", "y", (), 10))
    assert "y" not in r.shadowed                       # in transit: y reads nothing yet
    for _ in range(6):
        drive(r.request("z", "mail_send", "A", "z", "z", (), 1))
    assert "y" in r.shadowed and not r.mirror_violations   # delivered: y moves before it can read it


def test_circles_and_delay_keep_zero_detection():
    for kw in ({"locality": 0.9}, {"locality": 0.9, "mail_delay": 300}):
        rs = [run_incident(s, honest=48, pre=20, bias=0.3, funnel=3, export=True, migrate=True,
                           audit_mirror=True, merge=True, **kw) for s in range(4)]
        assert not any(r.extra["mirror_violations"] or r.extra["live_detected"] for r in rs)


def test_failed_validation_adopts_the_shadow_run():
    """On a failed validation the execution in S is kept as the request's run
    there: the caller moves, nothing is executed twice, and the worlds agree."""
    from aegis_testbed.shadow import ShadowRouter
    from aegis_testbed.world import World
    for adopt in (True, False):
        r = ShadowRouter(World(), (), export=True, migrate=True, audit_mirror=True, adopt=adopt, dual=False, twin=False)
        r.call("admin", "create_char", "A", "z", 0, ("gem",))
        for cid in ("x", "y"):
            r.call("admin", "create_char", "A", cid, 500, ())
        gem = next(iter(r.R.char("A", "z").items))
        lid = drive(r.request("z", "auction_list", "A", "z", gem, 50))
        r.flag("x", ["t"])
        gy = r.request("y", "auction_buyout", lid, "y")
        next(gy)
        assert drive(r.request("x", "auction_buyout", lid, "x"))
        try:
            while True:
                next(gy)
        except StopIteration as st:
            out = st.value
        assert "y" in r.shadowed and not out and r.mirror_diff() == set()


def test_gate_index_follows_a_rolled_back_validation():
    """A validation conflict rolls R back after the gate accepted the
    transaction; the gate's index must follow, or later honest requests on
    the same goods are rejected and their callers flagged."""
    from aegis_testbed.levers import TANTALUS
    from aegis_testbed.shadow_eval import run_incident
    res = [run_incident(s, honest=192, locality=0.9, **TANTALUS) for s in range(4)]
    assert sum(r.false_flags for r in res) == 0


def test_no_write_path_joins_as_a_migrated_account():
    from aegis_testbed.levers import TANTALUS
    from aegis_testbed.shadow_eval import run_incident
    res = run_incident(3, honest=48, **TANTALUS)
    assert res.extra["merge"]["innocent_moved"] >= res.collateral


def test_periodic_closure_bounds_containment():
    from aegis_testbed.levers import run_stream
    short = run_stream(0, close_every=1, honest=48)
    never = run_stream(0, close_every=None, honest=48)
    for r in (short, never):
        assert r["detected_rings"] == 0 and not r["invariant_broken"]
        assert r["audit_R"] == 0 and r["honest_sanctioned"] == 0
    assert short["sanctioned"] == 4 and short["closures"] >= 2
    assert short["contained_mean"] < never["contained_mean"] / 2
    assert short["lost"] <= never["lost"]
