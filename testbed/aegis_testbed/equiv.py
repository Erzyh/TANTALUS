"""Three checks that go beyond the consistency class of the distinguishing game.

transcripts  Under one schedule, is the contained world's transcript *equal* to the null
             world's?  The null world is the unmonitored server (no gate); the contained
             world runs TANTALUS.  Compared: every request of every account with its reply,
             every reading the ring takes after each of its requests, and what every account
             reads at the end.  Equality for all seeds leaves nothing in the transcript for a
             distinguisher of any kind, including one that counts frequencies over incidents.
             With ``canary`` two ring members also fire races between themselves and record
             the outcomes.
clawback     The operator's alternative to a shadow: let the duplicate into the real world,
             and at incident close re-execute the history with the invariants enforced, so
             every request that depended on duplicated value fails.  Measured against
             TANTALUS on the same seeds: honest accounts whose state the repair changes,
             honest requests it undoes, and whether the real world held duplicated value.
spray        An attacker that maximizes collateral by mailing every account it can.
"""

from __future__ import annotations

from .economy import Economy
from .gate import SigmaGate
from .oracle import audit
from .observe import profile
from .sched import drive
from .shadow import _ok, scoped
from .shadow_eval import R_FLAWS, run_incident
from .world import World

TANTALUS = {"policy": "singleton", "export": True, "migrate": True}
CANARY_FLAWS = R_FLAWS + ("auction_race",)


def _visible(req: list, router) -> list:
    """A request log as a client sees it: item identifiers are hidden facts (the projection
    shows item types), so each is replaced by its type."""
    types = dict(router.R.item_type)
    if router.S is not None:
        types.update(router.S.item_type)

    def vis(x):
        if isinstance(x, tuple):
            return tuple(vis(y) for y in x)
        if isinstance(x, list):
            return [vis(y) for y in x]
        return types.get(x, x) if isinstance(x, str) else x

    return [(rid, caller, method, vis(args), vis(res)) for rid, caller, method, args, res in req]


def _pair(seed: int, canary: bool, **kw) -> dict:
    logs = {}
    for name, cond in (("null", {"control": True}), ("contained", TANTALUS)):
        req, views, final, can = [], [], [], ([] if canary else None)
        r = run_incident(seed, req_log=req, log=views, final=final, canary=can,
                         flaws=CANARY_FLAWS if canary else R_FLAWS, **cond, **kw)
        logs[name] = (_visible(req, final[1]), views, final[0], can, r, final[1])
    a, b = logs["null"], logs["contained"]
    r, router = b[4], b[5]
    return {
        "requests": len(a[0]),
        "same_requests": a[0] == b[0],
        "same_views": a[1] == b[1],
        "same_final": a[2] == b[2],
        "same_canary": a[3] == b[3],
        "canary_races": len(a[3] or ()),
        "canary_outcomes": sorted({str(x[1:]) for x in (a[3] or ())}),
        "flags": router.stats["flags"],
        "admitted": router.stats["admitted"],
        "rerouted": router.stats["commit_conflicts"],
        "inflight": router.stats["inflight"],
        "inflight_carried": router.stats["inflight_carried"],
        "inflight_carried_diverged": router.stats["inflight_carried_diverged"],
        "collateral": r.collateral,
        # honest accounts in C at the end, and those among them whose state differs between the worlds
        "moved_differ": sum(1 for c in router.shadowed if c.startswith("h")
                            and profile(router.R, c) != profile(router.S, c)),
        "audit_R": r.audit_R,
        "audit_S": r.audit_S,
        "null_audit": a[4].audit_R,
    }


def transcript_study(seeds: int = 200, honest_sizes=(12, 48), biases=(0.8, 0.3), canary: bool = False,
                     pre: int = 20, post: int = 10, **variant) -> list[dict]:
    """variant: router options that replace the full mechanism's, for an ablation."""
    rows = []
    saved = dict(TANTALUS)
    TANTALUS.update(variant)
    for honest in honest_sizes:
        for bias in biases:
            res = [_pair(s, canary, honest=honest, pre=pre, post=post, bias=bias, funnel=1 if canary else 3)
                   for s in range(seeds)]
            row = {"honest": honest, "bias": bias, "canary": canary, "incidents": seeds,
                   "requests": sum(x["requests"] for x in res)}
            for k in ("same_requests", "same_views", "same_final", "same_canary"):
                row[k] = sum(x[k] for x in res)
            row["variant"] = dict(variant)
            for k in ("canary_races", "flags", "admitted", "rerouted", "audit_R", "audit_S", "null_audit", "collateral",
                      "moved_differ"):
                row[k] = sum(x[k] for x in res)
            row["collateral_frac"] = sum(x["collateral"] for x in res) / seeds / honest
            row["canary_outcomes"] = sorted({o for x in res for o in x["canary_outcomes"]})
            rows.append(row)
            print("transcripts", row, flush=True)
    TANTALUS.clear()
    TANTALUS.update(saved)
    return rows


# ------------------------------------------------------------------ claw-back
def _replay(req_log: list, flaws) -> tuple[World, dict]:
    """Re-execute a recorded history one request at a time with the invariants enforced."""
    world = World(gate=SigmaGate())
    econ = Economy(world, flaws)
    out = {}
    for rid, caller, method, args, res in req_log:
        if res == "sync":
            world.scope = rid
            try:
                getattr(econ, method)(*args)
            finally:
                world.scope = None
            continue
        try:
            out[rid] = drive(scoped(world, rid, getattr(econ, method)(*args)))
        except Exception:
            out[rid] = None
    return world, out


def _clawback(seed: int, **kw) -> dict:
    req, final = [], []
    null = run_incident(seed, control=True, req_log=req, final=final, **kw)
    honest = {c for c in final[0] if c.startswith("h")}
    world, out = _replay(req, R_FLAWS)
    first = next((i for i, x in enumerate(req) if x[2] == "vendor_sell" and x[1] == "x0"), len(req))
    undone = [(i, x) for i, x in enumerate(req) if x[4] != "sync" and x[1] in honest and _ok(x[4]) and not _ok(out[x[0]])]
    changed = {c for c in honest if final[0][c] != profile(world, c)}
    moved = run_incident(seed, merge=True, **TANTALUS, **kw)
    m = moved.extra["merge"]
    return {
        "honest_requests": sum(1 for x in req if x[4] != "sync" and x[1] in honest),
        "cb_undone": len(undone),
        "cb_undone_before_exploit": sum(1 for i, _ in undone if i < first),
        "cb_affected": len(changed | {x[1] for _, x in undone}),
        "cb_real_world_violations": null.audit_R,
        "cb_repaired_violations": len(audit(world)),
        "t_migrated": m.get("innocent_moved", 0),
        "t_undone": m.get("honest_dropped", 0),
        "t_real_world_violations": moved.audit_R,
        "t_detected": moved.extra["live_detected"],
    }


def clawback_study(seeds: int = 100, honest_sizes=(12, 48, 192), posts=(10, 20, 40), bias: float = 0.3) -> list[dict]:
    rows = []
    for honest in honest_sizes:
        for post in posts:
            res = [_clawback(s, honest=honest, pre=20, post=post, bias=bias, funnel=3) for s in range(seeds)]
            n = seeds
            hr = sum(x["honest_requests"] for x in res)
            row = {"honest": honest, "post": post, "incidents": n,
                   "clawback_affected_frac": sum(x["cb_affected"] for x in res) / n / honest,
                   "clawback_undone_frac": sum(x["cb_undone"] for x in res) / hr,
                   "clawback_undone_before_exploit": sum(x["cb_undone_before_exploit"] for x in res),
                   "clawback_real_world_dirty": sum(x["cb_real_world_violations"] > 0 for x in res) / n,
                   "clawback_repaired_violations": sum(x["cb_repaired_violations"] for x in res),
                   "tantalus_migrated_frac": sum(x["t_migrated"] for x in res) / n / honest,
                   "tantalus_undone_frac": sum(x["t_undone"] for x in res) / hr,
                   "tantalus_real_world_dirty": sum(x["t_real_world_violations"] > 0 for x in res) / n,
                   "tantalus_detected": sum(x["t_detected"] for x in res) / n}
            rows.append(row)
            print("clawback", row, flush=True)
    return rows


# ---------------------------------------------------------------------- spray
def spray_study(seeds: int = 30, honest_sizes=(48, 192), delays=(0, 100, 1000), post: int = 20) -> list[dict]:
    rows = []
    for honest in honest_sizes:
        for spray in (False, True):
            for delay in delays if spray else (0,):
                res = [run_incident(s, honest=honest, pre=20, post=post, bias=0.3, funnel=3, spray=spray,
                                    mail_delay=delay, **TANTALUS) for s in range(seeds)]
                row = {"honest": honest, "spray": spray, "mail_delay": delay, "incidents": seeds,
                       "collateral_frac": sum(r.collateral for r in res) / seeds / honest,
                       "detected": sum(r.extra["live_detected"] for r in res) / seeds,
                       "requests": sum(r.extra["requests"] for r in res) / seeds}
                rows.append(row)
                print("spray", row, flush=True)
    return rows


if __name__ == "__main__":
    import json
    import sys

    what = set(sys.argv[1:]) or {"transcripts", "canary", "ablation", "clawback", "spray"}
    out = {}
    if "transcripts" in what:
        out["transcripts"] = transcript_study()
    if "canary" in what:
        out["canary"] = transcript_study(canary=True)
    if "ablation" in what:
        # the probes against validation by one execution in S, and transcripts without the commit in R
        out["canary_one_execution"] = transcript_study(100, canary=True, twin=False)
        out["transcripts_write_closure"] = transcript_study(100, dual=False)
        out["transcripts_long"] = transcript_study(100, honest_sizes=(48, 192), biases=(0.3,), post=40)
    if "clawback" in what:
        out["clawback"] = clawback_study()
    if "spray" in what:
        out["spray"] = spray_study()
    try:
        prev = json.load(open("equiv_results.json"))
    except FileNotFoundError:
        prev = {}
    prev.update(out)
    json.dump(prev, open("equiv_results.json", "w"), indent=1)
