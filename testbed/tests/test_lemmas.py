"""Lemma 21 (mirror invariant) and Lemma 22 (service accounts): the
conditions hold where claimed, and each is necessary (counterexamples)."""
from aegis_testbed.economy import Economy
from aegis_testbed.payments import Payments, run_payment_incident
from aegis_testbed.sched import drive
from aegis_testbed.shadow import ShadowRouter, singleton
from aegis_testbed.shadow_eval import run_incident
from aegis_testbed.world import World


def test_mirror_invariant_holds_with_export_migrate_and_commit_recheck():
    for seed in range(6):
        r = run_incident(seed, honest=12, bias=0.3, funnel=3, export=True, migrate=True, audit_mirror=True)
        assert r.extra["mirror_violations"] == {} and r.extra["mirror_checks"] > 0
        assert not r.extra["live_detected"]


def test_global_aggregate_needs_no_replay_under_validation():
    """Each world computes the aggregate over its own state; a mirrored sale
    whose price would differ fails validation and its seller migrates, so the
    invariant holds without replay (replay only lowers collateral)."""
    class Global(Economy):
        price_mode = "global"
    for s in range(8):
        r = run_incident(s, honest=12, bias=0.3, funnel=3, export=True, migrate=True, economy=Global,
                         audit_mirror=True)
        assert r.extra["mirror_violations"] == {} and not r.extra["live_detected"]


def test_global_price_rule_is_respected_in_the_shadow():
    """CEX2c regression: without replay, the contained world's prices follow
    the public price rule exactly as a single world does."""
    class Global(Economy):
        price_mode = "global"

    def run(contained):
        r = ShadowRouter(World(), (), economy=Global, export=True, migrate=True, audit_mirror=True)
        for c in ("x", "y"):
            r.call("admin", "create_char", "A", c, 0, ("gem", "gem", "gem", "gem"))
        if contained:
            r.flag("x", ["t"])

        def sell(c):
            w = r.world_of(c)
            before = w.char("A", c).gold
            drive(r.request(c, "vendor_sell", "A", c, sorted(w.char("A", c).items)[0]))
            return r.world_of(c).char("A", c).gold - before
        return [sell("y"), sell("x"), sell("x"), sell("y")], r
    null, _ = run(False)
    cont, r = run(True)
    assert cont == null and not r.mirror_violations


def test_private_service_without_slack_migrates_the_caller():
    """A merchant's hidden balance may differ across worlds.  Without slack a
    customer's refund would succeed in R and fail in S; validation by
    execution catches it, the customer moves into S and the refund fails
    there, in the one world the customer and everyone else read."""
    router = ShadowRouter(World(("A",)), (), singleton, economy=Payments, export=True, migrate=True,
                          audit_mirror=True, dual=False)
    for cid, g in (("x", 100), ("c", 100), ("m", 0), ("bank", 0)):
        router.call("admin", "create_char", "A", cid, g, ())
    ox = drive(router.request("x", "pay", "A", "x", "m", 40))
    oc = drive(router.request("c", "pay", "A", "c", "m", 60))
    drive(router.request("m", "transfer", "A", "m", "bank", 30))      # R and S: m = 70
    router.flag("x", ["test"])                                           # x contained
    assert drive(router.request("x", "refund", "A", "x", "m", ox))      # S only: m = 30 in S
    assert not drive(router.request("c", "refund", "A", "c", "m", oc))  # validated: fails, c moves
    assert "c" in router.shadowed and router.stats["commit_conflicts"] == 1
    assert router.mirror_diff() == set()


def test_hidden_and_public_pools_are_both_undetected():
    E = dict(export=True, migrate=True, audit_mirror=True)
    for pool in ("hidden", "public"):
        rs = [run_payment_incident(s, pool=pool, **E) for s in range(8)]
        assert not any(r["invariant_broken"] or r["live_detected"] for r in rs)


def test_commit_time_recheck_closes_the_interleaving_hole():
    """y starts buying z's listing while everyone is in R; before y commits,
    contained x buys the same listing in S (z joins S).  Without the
    recheck, y's purchase lands in R and fails in S (a split y can see).
    With it, y's R transaction aborts, y moves into S, and the request runs
    there: one world, one outcome."""
    for recheck in (False, True):
        router = ShadowRouter(World(("A",)), (), singleton, export=True, migrate=True, audit_mirror=True, dual=False, twin=False)
        router.call("admin", "create_char", "A", "z", 0, ("gem",))
        for cid in ("x", "y"):
            router.call("admin", "create_char", "A", cid, 500, ())
        gem = next(iter(router.R.char("A", "z").items))
        lid = drive(router.request("z", "auction_list", "A", "z", gem, 50))
        router.flag("x", ["test"])
        if not recheck:
            router.R.precommit = None
        y_req = router.request("y", "auction_buyout", lid, "y")
        next(y_req)                                                   # y suspended mid-request
        assert drive(router.request("x", "auction_buyout", lid, "x"))  # in S; z joins S
        try:
            while True:
                next(y_req)
        except StopIteration as stop:
            y_result = stop.value
        if recheck:
            assert "y" in router.shadowed and not y_result and router.mirror_diff() == set()
        else:
            assert y_result and ("account", "y") in router.mirror_diff()


def test_inbound_credit_over_range_is_rerouted():
    """An inbound credit that would cross RANGE in S (but not in R) must not
    be exempt from the commit-time recheck."""
    from aegis_testbed.shadow import CrossWorldConflict
    from aegis_testbed.world import INT32_MAX
    import pytest
    from aegis_testbed import shadow as sh

    class _Ch:
        def __init__(self, g):
            self.gold = g
    class _S:
        def char(self, shard, cid):
            return _Ch(INT32_MAX - 5)
    class _E:
        INBOUND_ONLY = ()
        def is_private(self, cid):
            return False
    r = sh.ShadowRouter.__new__(sh.ShadowRouter)
    r.migrate, r.S, r.econ_R = True, _S(), _E()
    r._callers = {"q": ("y", "mail_send")}
    r.shadowed = {"x"}
    # R sees x at 10 gold, credit of 10; in S x already holds INT32_MAX-5
    with pytest.raises(CrossWorldConflict):
        r._precommit("q", [("set_gold", 0, "x", 10, 20)])
    r.S = type("S2", (), {"char": lambda self, s, c: _Ch(100)})()
    r._precommit("q", [("set_gold", 0, "x", 10, 20)])


# ------------------------------------------- regressions for the counterexamples
def _stale_read_router():
    r = ShadowRouter(World(), {"auction_race"}, export=True, migrate=True, audit_mirror=True)
    r.call("admin", "create_char", "A", "x", 5, ())
    r.call("admin", "create_char", "A", "s", 5, ("sword",))
    r.call("admin", "create_char", "A", "b", 9, ())
    return r


def test_cex_stale_read_in_flawed_service_is_caught():
    """CEX3: a check-then-act buyout reads 'active', suspends, and commits
    after the listing was cancelled.  Re-executing it in S would fail while R
    succeeds; validation by execution moves b into S instead."""
    r = _stale_read_router()
    sword = sorted(r.R.char("A", "s").items)[0]
    lid = drive(r.request("s", "auction_list", "A", "s", sword, 3))
    r.flag("x", ["t"])
    gb = r.request("b", "auction_buyout", lid, "b")
    next(gb)
    drive(r.request("s", "auction_cancel", lid, "s"))
    mid = drive(r.request("s", "mail_send", "A", "s", "b", (sword,), 0))
    drive(r.request("b", "mail_claim", "b", mid))
    try:
        while True:
            next(gb)
    except StopIteration:
        pass
    assert r.mirror_diff() == set() and not r.mirror_violations


def test_cex_request_in_flight_at_fork_is_validated():
    """CEX1: a trade in flight when S forks commits afterwards; it is
    validated like any other request, so its outcome holds in S too."""
    from aegis_testbed.observe import profile
    r = ShadowRouter(World(), {"sell_race"}, export=True, migrate=True, audit_mirror=True)
    r.call("admin", "create_char", "A", "x", 5, ("gem",))
    r.call("admin", "create_char", "A", "y", 5, ("sword",))
    gem = sorted(r.R.char("A", "x").items)[0]
    sword = sorted(r.R.char("A", "y").items)[0]
    gy = r.request("y", "trade_simple", "A", "y", "x", (sword,), 1)
    next(gy)
    ga = r.request("x", "vendor_sell", "A", "x", gem)
    next(ga)
    gb = r.request("x", "vendor_sell", "A", "x", gem)
    next(gb)
    for g in (ga, gb):
        try:
            while True:
                next(g)
        except StopIteration:
            pass
        except Exception:
            pass
    assert r.S is not None
    try:
        while True:
            next(gy)
    except StopIteration as st:
        y_out = st.value
    world = r.world_of("y")
    assert y_out and sword not in world.char("A", "y").items
    assert profile(r.R, "y") == profile(r.S, "y") or "y" in r.shadowed


def test_cex_migration_follows_actual_writes():
    """CEX2a/b: a failed contained mail moves no one, and buying a contained
    account's untouched pre-flag listing keeps the buyer in R."""
    r = ShadowRouter(World(), (), export=True, migrate=True, audit_mirror=True)
    for c in ("x", "y", "w"):
        r.call("admin", "create_char", "A", c, 5, ("sword",))
    sword = sorted(r.R.char("A", "x").items)[0]
    lid = drive(r.request("x", "auction_list", "A", "x", sword, 3))
    r.flag("x", ["t"])
    assert not drive(r.request("x", "mail_send", "A", "x", "w", (), 10**6))
    assert drive(r.request("y", "auction_buyout", lid, "y"))
    assert r.shadowed == {"x"} and r.mirror_diff() == set()


def test_cex_rollback_restores_id_counters():
    """CEX4: an R attempt aborted by validation must not shift the ids the
    rerun and its merge-back replay allocate."""
    r = ShadowRouter(World(), (), export=True, migrate=True)
    for c, items in (("x", ()), ("s", ("sword",)), ("y", ())):
        r.call("admin", "create_char", "A", c, 20, items)
    sword = sorted(r.R.char("A", "s").items)[0]
    lid = drive(r.request("s", "auction_list", "A", "s", sword, 3))
    r.flag("x", ["t"])
    gy = r.request("y", "auction_buyout", lid, "y")
    next(gy)
    drive(r.request("x", "mail_send", "A", "x", "y", (), 1))
    try:
        while True:
            next(gy)
    except StopIteration:
        pass
    s_mid = [m for m, v in r.S.mail.items() if v.to == "s" and v.frm == "auction"][0]
    drive(r.request("s", "mail_claim", "s", s_mid))
    out = r.merge_back({"y", "s"})
    assert out.get("dropped", 0) == 0


def test_preimage_recheck_alone_misses_the_stale_read():
    """The earlier design (start-time migration + pre-image recheck) admits
    the stale-read buyout; validation by execution does not."""
    for validate, leaks in ((False, True), (True, False)):
        r = ShadowRouter(World(), {"auction_race"}, export=True, migrate=True, validate=validate,
                         audit_mirror=True)
        r.call("admin", "create_char", "A", "x", 5, ())
        r.call("admin", "create_char", "A", "s", 5, ("sword",))
        r.call("admin", "create_char", "A", "b", 9, ())
        sword = sorted(r.R.char("A", "s").items)[0]
        lid = drive(r.request("s", "auction_list", "A", "s", sword, 3))
        r.flag("x", ["t"])
        gb = r.request("b", "auction_buyout", lid, "b")
        next(gb)
        drive(r.request("s", "auction_cancel", lid, "s"))
        mid = drive(r.request("s", "mail_send", "A", "s", "b", (sword,), 0))
        drive(r.request("b", "mail_claim", "b", mid))
        try:
            while True:
                next(gb)
        except StopIteration:
            pass
        assert bool(r.mirror_diff()) == leaks
