"""Ring-incident experiment for the shadow world.

A population of honest players and one abuse ring (the attacker plus alts or
confederates who trade and mail mostly among themselves) plays on the real
world.  Midway the attacker fires a double-sell race (E2) against a flawed
vendor; the Σ-gate rejects the second sell and flags the attacker.  The
closure policy chooses who is diverted with it, play continues on both
worlds, and at the end every ring member compares notes with the attacker
out of band.

Per run we record: whether the attacker was flagged; whether any ring pair
saw a split (detection); recall of the ring and collateral honest accounts
in the closure; mirrored requests and divergences; and Σ-audits of R and S.
"""

from __future__ import annotations

import random
from dataclasses import dataclass, field

from .oracle import audit
from .sched import Op, Scheduler
from .shadow import (ClosurePolicy, ShadowRouter, affinity_closure, compare_out_of_band, fixed_closure,
                     interaction_closure, singleton, v_board, v_mail, v_profile)
from .world import World

ITEMS = ("sword", "potion", "gem", "shield")
R_FLAWS = ("sell_race", "trade_toctou")  # flaws that honest load never trips (gate rejects = 0)


@dataclass
class IncidentResult:
    flagged: bool
    detected: bool
    channels: list[str]
    ring_recall: float
    collateral: int
    shadowed: int
    mirrored: int
    divergences: int
    boundary_refusals: int
    shadow_triggers: int
    retry_paid_twice: int
    shadow_repairs: int
    audit_R: int
    audit_S: int
    false_flags: int = 0
    extra: dict = field(default_factory=dict)


def race(*gens: Op) -> Op:
    """Step several requests alternately, as a client firing packets back to back."""
    live = list(gens)
    results: list = [None] * len(gens)
    idx = {id(g): i for i, g in enumerate(gens)}
    while live:
        for g in list(live):
            try:
                label = next(g)
            except StopIteration as stop:
                results[idx[id(g)]] = stop.value
                live.remove(g)
                continue
            except Exception as exc:
                results[idx[id(g)]] = exc
                live.remove(g)
                continue
            yield label
    return results


def _slot(w: World, iid: str) -> tuple:
    """Where a client sees an item in a bag: by type, then by the place the item took.  A
    honeytoken takes the place of the identifier it duplicates, as a repaired row keeps its slot."""
    return (w.item_type[iid], w.alias.get(iid, iid))


def _seen(router: ShadowRouter, reader: str, shard: str, target: str):
    """Another account's character as ``reader`` sees it: a reader in R sees a contained
    account through view export (Definition 1), as it is in S."""
    if router.export and router.S is not None and reader not in router.shadowed and target in router.shadowed:
        return router.S.char(shard, target)
    return router.world_of(reader).char(shard, target)


def _action(router: ShadowRouter, rng: random.Random, cid: str, peers: list[str], ring: set[str],
            bias: float = 0.8, group: list[str] | None = None, locality: float = 0.0) -> Op:
    w = router.world_of(cid)
    shard = w.locate(cid)
    me = w.char(shard, cid)
    own = sorted(me.items, key=lambda i: _slot(w, i))
    local = group is not None and cid not in ring and rng.random() < locality
    if cid in ring and rng.random() < bias:
        pool = sorted(ring - {cid})
    elif local:
        pool = group
    else:
        pool = peers
    to = rng.choice(pool)
    action = rng.choice(("sell", "mail", "mail", "claim", "list", "buy", "cancel", "trade", "trade"))
    if action == "sell" and own:
        yield from router.request(cid, "vendor_sell", shard, cid, rng.choice(own))
    elif action == "mail":
        if own and rng.random() < 0.5:
            yield from router.request(cid, "mail_send", shard, cid, to, (rng.choice(own),), 0)
        elif me.gold:
            yield from router.request(cid, "mail_send", shard, cid, to, (), rng.randint(1, me.gold))
    elif action == "claim":
        for mid in sorted(m for m, mail in w.mail.items() if mail.to == cid and mail.due <= w.now):
            yield from router.request(cid, "mail_claim", cid, mid)
    elif action == "list" and own:
        yield from router.request(cid, "auction_list", shard, cid, rng.choice(own), rng.randint(10, 200))
    elif action == "buy":
        open_ = sorted(l for l, x in w.auction.items() if x.state == "active" and x.seller != cid)
        if router.export and router.S is not None and cid not in router.shadowed:
            # a real player reads the board through view export (Definition 1):
            # contained sellers' listings as they are in S
            sh = router.shadowed
            open_ = sorted([l for l in open_ if w.auction[l].seller not in sh] +
                           [l for l, x in router.S.auction.items()
                            if x.state == "active" and x.seller in sh and x.seller != cid])
        if local:  # a player shops mostly among its own circle's listings
            open_ = [l for l in open_ if w.auction[l].seller in group] or open_
        if open_:
            yield from router.request(cid, "auction_buyout", rng.choice(open_), cid)
    elif action == "cancel":
        mine = sorted(l for l, x in w.auction.items() if x.state == "active" and x.seller == cid)
        if mine:
            yield from router.request(cid, "auction_cancel", rng.choice(mine), cid)
    elif action == "trade" and own and _seen(router, cid, shard, to) is not None:
        pg = _seen(router, cid, shard, to).gold
        yield from router.request(cid, "trade_simple", shard, cid, to, (rng.choice(own),),
                                  rng.randint(0, pg) if pg else 0)


def _player(router, rng, cid, peers, ring, actions, failed: list[int], bias: float = 0.8, probe=None,
            group=None, locality: float = 0.0) -> Op:
    for _ in range(actions):
        try:
            yield from _action(router, rng, cid, peers, ring, bias, group, locality)
        except Exception:
            failed[0] += 1
        if probe is not None:
            probe(cid)
        yield "think"


def _loot(router: ShadowRouter, cid: str, n: int) -> Op:
    """A fresh sword reaches the attacker's bag (a drop, delivered by mail)."""
    mule = f"{cid}-mule{n}"
    shard = router.world_of(cid).locate(cid)
    (item,) = router.call("admin", "create_char", shard, mule, 0, ("sword",))
    mid = yield from router.request(mule, "mail_send", shard, mule, cid, (item,), 0)
    yield from router.request(cid, "mail_claim", cid, mid)
    return item


def _double_sell(router: ShadowRouter, cid: str, item: str) -> Op:
    shard = router.world_of(cid).locate(cid)
    res = yield from race(router.request(cid, "vendor_sell", shard, cid, item),
                          router.request(cid, "vendor_sell", shard, cid, item))
    router.exploit_log.append(tuple(r is True for r in res))
    return res


def _funnel(router: ShadowRouter, cid: str, receivers: list[str]) -> Op:
    """Pass the exploit's proceeds on: the point of a ring (fences, mains)."""
    for to in receivers:
        w = router.world_of(cid)
        shard = w.locate(cid)
        gold = w.char(shard, cid).gold
        if gold >= len(receivers):
            yield from router.request(cid, "mail_send", shard, cid, to, (), gold // (len(receivers) + 1))


def _spray(router: ShadowRouter, cid: str, targets: list[str]) -> Op:
    """An attacker that maximizes collateral: one gold piece to every account it can mail."""
    for to in targets:
        w = router.world_of(cid)
        shard = w.locate(cid)
        if w.char(shard, cid).gold >= 1:
            yield from router.request(cid, "mail_send", shard, cid, to, (), 1)
            yield "think"


def _canary(router: ShadowRouter, rng: random.Random, cid: str, partner: str, log: list) -> Op:
    """A probe two coalition members run between themselves: requests of both accounts fired
    back to back so that they race, and the pair of outcomes is recorded."""
    w = router.world_of(cid)
    shard = w.locate(cid)
    own = sorted(w.char(shard, cid).items, key=lambda i: _slot(w, i))
    if not own:
        return
    item = rng.choice(own)
    kind = rng.choice(("buy-cancel", "buy-cancel", "trade-sell", "sell-sell"))
    if kind == "buy-cancel":
        lid = yield from router.request(cid, "auction_list", shard, cid, item, rng.randint(1, 5))
        if lid is None:
            return
        res = yield from race(router.request(partner, "auction_buyout", lid, partner),
                              router.request(cid, "auction_cancel", lid, cid))
    elif kind == "trade-sell":
        res = yield from race(router.request(cid, "trade_simple", shard, cid, partner, (item,), 0),
                              router.request(cid, "vendor_sell", shard, cid, item))
    else:
        res = yield from race(router.request(cid, "vendor_sell", shard, cid, item),
                              router.request(cid, "vendor_sell", shard, cid, item))
    log.append((cid, kind, tuple(r if isinstance(r, bool) else type(r).__name__ for r in res)))


def _canary_player(router, rng, cid, partner, peers, ring, actions, failed, bias, probe, log) -> Op:
    for _ in range(actions):
        try:
            if rng.random() < 0.5:
                yield from _canary(router, rng, cid, partner, log)
            else:
                yield from _action(router, rng, cid, peers, ring, bias)
        except Exception:
            failed[0] += 1
        if probe is not None:
            probe(cid)
        yield "think"


def _attacker(router, rng, cid, peers, ring, pre, post, failed: list[int], bias: float = 0.8,
              funnel: tuple[str, ...] = (), probe=None, spray: tuple[str, ...] = ()) -> Op:
    yield from _player(router, rng, cid, peers, ring, pre, failed, bias, probe)
    item = yield from _loot(router, cid, 1)
    yield from _double_sell(router, cid, item)  # real world: rejected, flagged
    yield from _player(router, rng, cid, peers, ring, post // 2, failed, bias, probe)
    # the attacker retries the same exploit -- now inside S
    item = yield from _loot(router, cid, 2)
    results = yield from _double_sell(router, cid, item)
    router.stats["retry_paid_twice"] += all(r is True for r in results)
    try:
        yield from _funnel(router, cid, list(funnel))
        yield from _spray(router, cid, list(spray))
    except Exception:
        failed[0] += 1
    yield from _player(router, rng, cid, peers, ring, post - post // 2, failed, bias, probe)


def run_incident(
    seed: int,
    policy: str | ClosurePolicy = "singleton",
    *,
    honest: int = 12,
    ring_size: int = 4,
    pre: int = 10,
    post: int = 10,
    bias: float = 0.8,
    funnel: int = 0,
    taint_hops: int | None = None,
    export: bool = False,
    migrate: bool = False,
    migrate_hops: int | None = None,
    live: bool = True,
    merge: bool = False,
    control: bool = False,
    log: list | None = None,
    economy=None,
    audit_mirror: bool = False,
    mirror_all: bool = True,
    recheck: bool = True,
    deceive: bool = True,
    log_sync: bool = False,
    locality: float = 0.0,
    group_size: int = 8,
    mail_delay: int = 0,
    outcomes: list | None = None,
    admit_first: bool = True,
    sync_reroute: bool = True,
    dual: bool = True,
    twin: bool = True,
    flaws: tuple[str, ...] = R_FLAWS,
    canary: list | None = None,
    spray: bool = False,
    req_log: list | None = None,
    final: list | None = None,
) -> IncidentResult:
    """bias: probability a ring member picks a ring peer for an interaction
    (0.8 = blatant ring; lower = a ring camouflaging as ordinary players).
    funnel: how many ring members receive the exploit's proceeds right after
    the retry (economic members); the rest are pure observers.
    taint_hops: dynamic taint closure radius (None = off).
    export / migrate: see ShadowRouter.
    live: ring members compare notes with the attacker after every one of
    their own requests (a time-resolved distinguisher), not only at the end."""
    rng = random.Random(seed)
    ring = [f"x{i}" for i in range(ring_size)]  # x0 is the attacker
    honest_ids = [f"h{i}" for i in range(honest)]
    everyone = ring + honest_ids
    if isinstance(policy, str):
        policy = {"singleton": singleton, "oracle": fixed_closure(ring)}[policy]
    from .economy import Economy
    econ = economy or Economy
    if mail_delay:
        econ = type(econ.__name__ + "Delayed", (econ,), {"mail_delay": mail_delay})
    router = ShadowRouter(World(), flaws, policy, taint_hops=taint_hops, export=export, migrate=migrate,
                          migrate_hops=migrate_hops, control=control, economy=econ,
                          audit_mirror=audit_mirror, mirror_all=mirror_all, recheck=recheck,
                          deceive=deceive, admit_first=admit_first, sync_reroute=sync_reroute, dual=dual, twin=twin)
    live_hits: dict[str, set] = {}
    router.outcomes = outcomes
    router.req_log = req_log

    tick = [0]

    def probe(cid: str) -> None:
        tick[0] += 1
        if log is not None:  # what this member can see (and later report out of band)
            # every member in this comparison posts its screen at the same tick
            for m in (ring if cid == ring[0] else [ring[0], cid]) if log_sync else [cid]:
                log.append((tick[0], m, tuple((t, v_profile(router, m, t)) for t in ring),
                            router.stats["boundary_refusals"], v_board(router, m),
                            tuple(((a, b), v_mail(router, m, a, b)) for a in ring for b in ring if a != b)))
        if router.S is None:
            return
        pairs = [(ring[0], c) for c in ring[1:]] if cid == ring[0] else [(ring[0], cid)]
        for a, b in pairs:
            ch = compare_out_of_band(router, a, b)
            if ch:
                live_hits.setdefault(b, set()).update(ch)
    for i, cid in enumerate(everyone):
        router.call("admin", "create_char", "AB"[i % 2], cid, rng.randint(100, 400),
                    tuple(rng.choice(ITEMS) for _ in range(3)))
    sched = Scheduler(seed=seed, max_steps=max(100_000, 400 * len(everyone)))
    failed = [0]
    ring_set = set(ring)
    pr = probe if live else None
    # social circles: honest players belong to groups of ``group_size`` and,
    # with probability ``locality``, interact within their group
    groups = {}
    if locality:
        for g in range(0, honest, group_size):
            members = honest_ids[g:g + group_size]
            for c in members:
                groups[c] = [m for m in members if m != c] or [p for p in honest_ids if p != c]
    for cid in everyone:
        peers = [p for p in everyone if p != cid]
        prng = random.Random(f"{seed}/{cid}")
        if cid == ring[0]:
            sched.spawn(cid, _attacker(router, prng, cid, peers, ring_set, pre, post, failed, bias,
                                       tuple(ring[1:1 + funnel]), pr, tuple(honest_ids) if spray else ()))
        elif canary is not None and cid in ring[-2:]:
            # the last two ring members probe with races between themselves
            partner = ring[-1] if cid == ring[-2] else ring[-2]
            sched.spawn(cid, _canary_player(router, prng, cid, partner, peers, ring_set, pre + post, failed, bias,
                                            pr, canary))
        else:
            sched.spawn(cid, _player(router, prng, cid, peers, ring_set, pre + post, failed, bias,
                                     pr if cid in ring_set else None, groups.get(cid), locality))
    sched.run()

    flagged_ids = {f[0] for f in router.flags}
    if final is not None:  # what every account reads at the end, and the router itself
        final.append({c: v_profile(router, c, c) for c in everyone})
        final.append(router)
    channels = sorted({ch for c in ring[1:] for ch in compare_out_of_band(router, ring[0], c)})
    shadowed = set(router.shadowed)
    t0 = router.joined_at.get(ring[0])
    windows = [router.joined_at[c] - t0 for c in ring[1:] if c in router.joined_at and t0 is not None]
    per_member = {c: bool(compare_out_of_band(router, ring[0], c)) for c in ring[1:]}
    econ = ring[1:1 + funnel]
    final_diff = bool(router.mirror_diff()) if router.S is not None and migrate else False
    merge_stats = {}
    if merge:
        # Incident closes (measured above, before this point).  The defender
        # cannot tell innocents from ring members: it merges back every
        # account that joined by migration and keeps the flag closure in S.
        moved = {c for c, d in router.depth.items() if d >= 1 and "-mule" not in c}
        merge_stats = router.merge_back(moved)
        merge_stats["innocent_moved"] = len(moved - ring_set)
        honest_set = set(honest_ids)
        merge_stats["honest_dropped"] = sum(n for c, n in router.dropped_by.items() if c in honest_set)
        merge_stats["honest_requests"] = honest * post
    return IncidentResult(
        flagged=ring[0] in flagged_ids,
        detected=bool(channels),
        channels=channels,
        ring_recall=len(shadowed & ring_set) / len(ring_set),
        collateral=len({c for c in shadowed - ring_set if "-mule" not in c}),
        shadowed=len(shadowed),
        mirrored=router.stats["mirrored"],
        divergences=router.stats["divergences"],
        boundary_refusals=router.stats["boundary_refusals"],
        shadow_triggers=router.stats["shadow_triggers"],
        retry_paid_twice=router.stats["retry_paid_twice"],
        shadow_repairs=router.S.gate.stats["repairs"] if router.S else 0,
        audit_R=len(audit(router.R)),
        audit_S=len(audit(router.S)) if router.S else 0,
        false_flags=len(flagged_ids - {ring[0]}),
        extra={
            "exposed": sum(w > 0 for w in windows),
            "window": sum(windows) / len(windows) if windows else 0.0,
            "econ_detected": any(per_member[c] for c in econ),
            "observer_detected": any(per_member[c] for c in ring[1 + funnel:]),
            "taint_joins": router.stats["taint_joins"],
            "live_detected": bool(live_hits) or bool(channels),
            "live_channels": sorted({c for v in live_hits.values() for c in v}),
            "live_econ": any(c in live_hits for c in econ),
            "live_observer": any(c in live_hits for c in ring[1 + funnel:]),
            "merge": merge_stats,
            "exploit_outcomes": list(router.exploit_log),
            "mirror_violations": dict(router.mirror_violations),
            "requests": router.stats["requests"],
            "shadow_requests": router.stats["shadow_requests"],
            "commit_conflicts": router.stats["commit_conflicts"],
            "cow_accounts": _cow_accounts(router),
            "mirror_checks": router.stats["mirror_checks"],
            "final_diff": final_diff,
            "admitted": router.stats["admitted"],
            "dual_commits": router.stats["dual_commits"],
        },
    )


def _cow_accounts(router: ShadowRouter) -> int:
    """Accounts whose S state differs from R: what a copy-on-write fork
    would have to store (shadowed or not)."""
    R, S = router.R, router.S
    if S is None:
        return 0
    n = 0
    for shard in set(R.shards) | set(S.shards):
        rs, ss = R.shards.get(shard, {}), S.shards.get(shard, {})
        for cid in set(rs) | set(ss):
            a, b = rs.get(cid), ss.get(cid)
            n += (a is None) != (b is None) or (a is not None and (a.gold != b.gold or a.items != b.items))
    return n


POLICIES: tuple[tuple[str, str | ClosurePolicy], ...] = (
    ("singleton", "singleton"),
    ("interaction>=8", interaction_closure(8)),
    ("interaction>=5", interaction_closure(5)),
    ("interaction>=3", interaction_closure(3)),
    ("interaction>=2", interaction_closure(2)),
    ("interaction>=1", interaction_closure(1)),
    ("oracle (true ring)", "oracle"),
)


def sweep(runs: int = 50, pre: int = 10) -> list[dict]:
    """pre: requests each player makes before the attack (history the closure sees)."""
    rows = []
    for name, pol in POLICIES:
        res = [run_incident(s, pol, pre=pre) for s in range(runs)]
        n = len(res)
        rows.append({
            "policy": name,
            "flagged": sum(r.flagged for r in res),
            "detected": sum(r.detected for r in res if r.flagged),
            "ring_recall": sum(r.ring_recall for r in res) / n,
            "collateral": sum(r.collateral for r in res) / n,
            "divergences": sum(r.divergences for r in res) / n,
            "mirrored": sum(r.mirrored for r in res) / n,
            "boundary_refusals": sum(r.boundary_refusals for r in res) / n,
            "false_flags": sum(r.false_flags for r in res),
            "audit_violations": sum(r.audit_R + r.audit_S for r in res),
            "channels": sorted({c for r in res for c in r.channels}),
            "runs": n,
        })
    return rows


CLOSURE_POLICIES: tuple[tuple[str, str | ClosurePolicy], ...] = (
    ("singleton (cheater pool)", "singleton"),
    ("interaction>=5", interaction_closure(5)),
    ("interaction>=3", interaction_closure(3)),
    ("affinity>=0.15", affinity_closure(0.15)),
    ("affinity>=0.25", affinity_closure(0.25)),
    ("oracle (true ring)", "oracle"),
)


def closure_sweep(runs: int = 30, honest_sizes=(12, 48), biases=(0.8, 0.5, 0.3), pre: int = 20) -> list[dict]:
    """Detection vs collateral across population size and ring camouflage."""
    rows = []
    for honest in honest_sizes:
        for bias in biases:
            for name, pol in CLOSURE_POLICIES:
                res = [run_incident(s, pol, honest=honest, pre=pre, bias=bias) for s in range(runs)]
                rows.append({
                    "honest": honest, "bias": bias, "policy": name,
                    "detected": sum(r.detected for r in res) / runs,
                    "ring_recall": sum(r.ring_recall for r in res) / runs,
                    "collateral": sum(r.collateral for r in res) / runs,
                    "collateral_frac": sum(r.collateral for r in res) / runs / honest,
                })
    return rows


TAINT_POLICIES: tuple[tuple[str, str | ClosurePolicy, int | None], ...] = (
    ("singleton (cheater pool)", "singleton", None),
    ("affinity>=0.25", affinity_closure(0.25), None),
    ("taint h=1", "singleton", 1),
    ("taint h=2", "singleton", 2),
    ("affinity>=0.25 + taint h=1", affinity_closure(0.25), 1),
    ("oracle (true ring)", "oracle", None),
)


def taint_sweep(runs: int = 30, honest_sizes=(12, 48), biases=(0.8, 0.3), ring_size: int = 4,
                pre: int = 20) -> list[dict]:
    """Economic members (receive proceeds) vs pure observers, against closures
    that read the interaction graph and the dynamic taint closure."""
    rows = []
    for honest in honest_sizes:
        for bias in biases:
            for funnel in (ring_size - 1, 1):
                for name, pol, hops in TAINT_POLICIES:
                    res = [run_incident(s, pol, honest=honest, pre=pre, bias=bias, funnel=funnel,
                                        taint_hops=hops) for s in range(runs)]
                    rows.append({
                        "honest": honest, "bias": bias, "economic": funnel,
                        "observers": ring_size - 1 - funnel, "policy": name,
                        "detected": sum(r.detected for r in res) / runs,
                        "econ_detected": sum(r.extra["econ_detected"] for r in res) / runs,
                        "observer_detected": sum(r.extra["observer_detected"] for r in res) / runs,
                        "ring_recall": sum(r.ring_recall for r in res) / runs,
                        "collateral": sum(r.collateral for r in res) / runs,
                        "exposed": sum(r.extra["exposed"] for r in res) / runs,
                        "audit": sum(r.audit_R + r.audit_S for r in res),
                    })
    return rows


MECHANISMS: tuple[tuple[str, dict], ...] = (
    ("cheater pool (singleton)", {"policy": "singleton"}),
    ("affinity>=0.25", {"policy": affinity_closure(0.25)}),
    ("taint h=1", {"policy": "singleton", "taint_hops": 1}),
    ("export only", {"policy": "singleton", "export": True}),
    ("export + taint h=1", {"policy": "singleton", "export": True, "taint_hops": 1}),
    ("export + migrate h=1", {"policy": "singleton", "export": True, "migrate": True, "migrate_hops": 1}),
    ("export + migrate h=2", {"policy": "singleton", "export": True, "migrate": True, "migrate_hops": 2}),
    ("export + migrate", {"policy": "singleton", "export": True, "migrate": True}),
    ("oracle closure", {"policy": "oracle"}),
    ("oracle + export + migrate", {"policy": "oracle", "export": True, "migrate": True}),
)


def mechanism_sweep(runs: int = 30, honest_sizes=(12, 48), biases=(0.8, 0.3), ring_size: int = 4,
                    pre: int = 20) -> list[dict]:
    """Time-resolved detection and collateral for each containment mechanism."""
    rows = []
    for honest in honest_sizes:
        for bias in biases:
            for funnel in (ring_size - 1, 0):
                for name, kw in MECHANISMS:
                    res = [run_incident(s, honest=honest, pre=pre, bias=bias, funnel=funnel, **kw)
                           for s in range(runs)]
                    rows.append({
                        "honest": honest, "bias": bias, "economic": funnel,
                        "observers": ring_size - 1 - funnel, "mechanism": name,
                        "end_detected": sum(r.detected for r in res) / runs,
                        "live_detected": sum(r.extra["live_detected"] for r in res) / runs,
                        "channels": sorted({c for r in res for c in r.extra["live_channels"]}),
                        "collateral": sum(r.collateral for r in res) / runs,
                        "collateral_frac": sum(r.collateral for r in res) / runs / honest,
                        "divergences": sum(r.divergences for r in res) / runs,
                        "audit": sum(r.audit_R + r.audit_S for r in res),
                    })
    return rows


def merge_sweep(runs: int = 30, honest_sizes=(12, 48), biases=(0.8, 0.3)) -> list[dict]:
    """Export + migrate, then merge every migrated account back into R."""
    rows = []
    for honest in honest_sizes:
        for bias in biases:
            res = [run_incident(s, honest=honest, pre=20, bias=bias, funnel=3, export=True, migrate=True,
                                merge=True) for s in range(runs)]
            att = sum(r.extra["merge"].get("attempted", 0) for r in res)
            mer = sum(r.extra["merge"].get("merged", 0) for r in res)
            rows.append({
                "honest": honest, "bias": bias,
                "live_detected": sum(r.extra["live_detected"] for r in res) / runs,
                "innocent_moved": sum(r.extra["merge"].get("innocent_moved", 0) for r in res) / runs,
                "replayed": att, "merged": mer, "merge_rate": mer / att if att else 1.0,
                "honest_dropped": sum(r.extra["merge"].get("honest_dropped", 0) for r in res) / runs,
                "harm": (sum(r.extra["merge"].get("honest_dropped", 0) for r in res)
                         / max(1, sum(r.extra["merge"].get("honest_requests", 0) for r in res))),
                "audit_R": sum(r.audit_R for r in res),
            })
    return rows
