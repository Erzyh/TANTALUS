"""View export + copy-on-write migration (Theorems 17, 18, 20)."""

import pytest

from aegis_testbed.sched import drive
from aegis_testbed.shadow import ShadowRouter, v_profile
from aegis_testbed.shadow_eval import R_FLAWS, run_incident
from aegis_testbed.world import World


def _router(**kw):
    kw.setdefault("dual", False)  # the write-closure rule on its own
    r = ShadowRouter(World(), R_FLAWS, export=True, migrate=True, **kw)
    for cid in ("x", "a", "b"):
        r.call("admin", "create_char", "A", cid, 100, ("sword",))
    r.flag("x", ["test"])
    return r


def test_export_shows_shadow_facts_to_real_readers():
    r = _router()
    drive(r.request("x", "vendor_sell", "A", "x", sorted(r.S.char("A", "x").items)[0]))
    assert v_profile(r, "a", "x") == v_profile(r, "x", "x") != (lambda: None)


def test_shadow_write_moves_the_written_account():
    r = _router()
    drive(r.request("x", "mail_send", "A", "x", "a", (), 0))
    assert "a" in r.shadowed and r.depth["a"] == 1


def test_mail_into_shadow_moves_no_one():
    r = _router()
    drive(r.request("a", "mail_send", "A", "a", "x", (), 5))
    assert r.shadowed == {"x"}


def test_real_trade_with_shadow_lands_in_one_world():
    """A real caller trading with a contained account stays in R when S
    executes the trade identically; otherwise it moves.  Either way no split."""
    r = _router()
    item = sorted(r.R.char("A", "a").items)[0]
    drive(r.request("a", "trade_simple", "A", "a", "x", (item,), 0))
    assert r.stats["boundary_refusals"] == 0 and r.mirror_diff() == set()


def test_hop_limit_stops_migration():
    r = _router(migrate_hops=1)
    drive(r.request("x", "mail_send", "A", "x", "a", (), 1))
    drive(r.request("a", "mail_send", "A", "a", "b", (), 1))
    assert "a" in r.shadowed and "b" not in r.shadowed


@pytest.mark.parametrize("seed", range(8))
@pytest.mark.parametrize("funnel", [3, 0])
def test_no_live_detection_with_singleton_closure(seed, funnel):
    r = run_incident(seed, "singleton", honest=12, pre=20, bias=0.3, funnel=funnel, export=True, migrate=True)
    assert r.flagged and not r.extra["live_detected"]
    assert r.audit_R == 0 and r.audit_S == 0


@pytest.mark.parametrize("seed", range(6))
def test_live_distinguisher_catches_taint_window(seed):
    hits = [run_incident(s, "singleton", honest=12, pre=20, bias=0.3, funnel=3, taint_hops=1).extra["live_detected"]
            for s in range(seed * 3, seed * 3 + 3)]
    assert any(hits)


@pytest.mark.parametrize("seed", range(6))
def test_merge_back_keeps_real_world_valid(seed):
    r = run_incident(seed, "singleton", honest=12, pre=20, bias=0.3, funnel=3, export=True, migrate=True, merge=True)
    m = r.extra["merge"]
    assert not r.extra["live_detected"] and r.audit_R == 0
    assert m.get("attempted", 0) < 5 or m["merged"] / m["attempted"] >= 0.6
