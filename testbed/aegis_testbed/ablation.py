"""Ablation: remove one component of the full mechanism at a time.

Full mechanism = Σ-gate trigger + deceptive repair + view export +
copy-on-write migration + commit-time validation by execution (+ private-state
exemption in payments).  Aggregate replay is an optional collateral shortcut.
"""

from __future__ import annotations

from .economy import Economy
from .payments import run_payment_incident
from .shadow_eval import run_incident


class _Global(Economy):
    price_mode = "global"


class _GlobalShared(Economy):
    price_mode = "global"
    share_aggregates = True


FULL = {"policy": "singleton", "export": True, "migrate": True}
VARIANTS = (
    ("full mechanism", {}),
    ("- view export", {"export": False}),
    ("- migration", {"migrate": False}),
    ("- commit-time validation", {"recheck": False}),
    ("- deceptive repair", {"deceive": False}),
    ("- commit in both worlds (write closure)", {"dual": False}),
    ("- execution in step (one execution in S at commit)", {"twin": False}),
    ("- admission of the first violation", {"admit_first": False}),
    ("migration bounded, h=1", {"migrate_hops": 1}),
    ("migration bounded, h=2", {"migrate_hops": 2}),
    ("global-price service", {"economy": _Global}),
    ("global-price service, + aggregate replay", {"economy": _GlobalShared}),
)


def ablation_sweep(runs: int = 30, settings=((12, 0.3), (48, 0.3))) -> list[dict]:
    rows = []
    for honest, bias in settings:
        for name, kw in VARIANTS:
            res = [run_incident(s, honest=honest, bias=bias, funnel=3, audit_mirror=True, **{**FULL, **kw})
                   for s in range(runs)]
            n = len(res)
            rows.append({
                "variant": name, "honest": honest, "bias": bias, "runs": n,
                "live_detected": sum(r.extra["live_detected"] for r in res) / n,
                "some_coalition_detects": sum(bool(r.extra["mirror_violations"]) or r.extra["live_detected"]
                                              for r in res) / n,
                "collateral_frac": sum(r.collateral for r in res) / n / honest,
                "fake_success": sum(r.retry_paid_twice for r in res) / n,
                "commit_conflicts": sum(r.extra["commit_conflicts"] for r in res) / n,
                "audits": sum(r.audit_R + r.audit_S for r in res),
            })
    # payments: the private-key exemption (Lemma 22) and an outcome-sensitive hidden pool
    for name, kw in (("payments: full (merchants private)", {}),
                     ("payments: - private-key exemption", {"private_merchants": False}),
                     ("payments: public AMM pool", {"pool": "public"}),
                     ("payments: hidden outcome-sensitive pool", {"pool": "hidden"}),
                     ("payments: merchants without slack", {"merchant_gold": 50})):
        res = [run_payment_incident(s, export=True, migrate=True, audit_mirror=True, **kw) for s in range(runs)]
        n = len(res)
        rows.append({
            "variant": name, "honest": 24, "bias": 0.3, "runs": n,
            "live_detected": sum(r["live_detected"] for r in res) / n,
            "some_coalition_detects": sum(r["invariant_broken"] or r["live_detected"] for r in res) / n,
            "collateral_frac": sum(r["collateral_frac"] for r in res) / n,
            "merchants_moved": sum(r["merchants_moved"] for r in res) / n,
            "fake_success": sum(r["retry_paid_twice"] for r in res) / n,
            "audits": sum(r["audit_R"] + r["audit_S"] for r in res),
        })
    return rows
