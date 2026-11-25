"""Dynamic taint closure: economic coalition members are contained; observers are not."""

from aegis_testbed.shadow import ShadowRouter
from aegis_testbed.shadow_eval import R_FLAWS, run_incident
from aegis_testbed.world import World


def _router(hops):
    r = ShadowRouter(World(), R_FLAWS, taint_hops=hops)
    for cid in ("x", "a", "b", "h"):
        r.call("admin", "create_char", "A", cid, 100, ("sword",))
    r.flag("x", ["test"])
    return r


def _send(r, frm, to, gold):
    from aegis_testbed.sched import drive
    return drive(r.request(frm, "mail_send", "A", frm, to, (), gold))


def test_value_from_shadow_pulls_receiver_in():
    r = _router(1)
    _send(r, "x", "a", 10)
    assert "a" in r.shadowed and r.depth["a"] == 1


def test_hops_bound_the_closure():
    r = _router(1)
    _send(r, "x", "a", 10)
    _send(r, "a", "b", 5)  # a is at depth 1 == hops: delivered in S only
    assert "b" not in r.shadowed


def test_empty_mail_and_inbound_value_do_not_taint():
    r = _router(2)
    _send(r, "x", "a", 0)
    _send(r, "h", "x", 5)  # real-world value into S does not move h
    assert r.shadowed == {"x"}


def test_taint_off_is_unchanged():
    r = _router(None)
    _send(r, "x", "a", 10)
    assert r.shadowed == {"x"}


def test_economic_ring_is_contained_under_camouflage():
    for seed in range(10):
        res = run_incident(seed, "singleton", honest=12, pre=20, bias=0.3, funnel=3, taint_hops=1)
        assert res.flagged and not res.detected and res.ring_recall == 1.0
        assert res.audit_R == 0 and res.audit_S == 0


def test_pure_observers_still_detect_without_taint_link():
    det = [run_incident(s, "singleton", honest=12, pre=20, bias=0.3, funnel=0, taint_hops=1).extra["observer_detected"]
           for s in range(10)]
    assert sum(det) >= 5
