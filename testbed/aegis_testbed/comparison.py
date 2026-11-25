"""Head-to-head against the closest prior designs, mapped onto one testbed.

Each baseline is the prior design's containment semantics, instantiated
with the same trigger (the Σ-gate) and the same deceptive repair, so that
only the containment differs:

  honey-patch      Araujo et al., CCS'14.  The attacker is forked into a
                   decoy that receives only traffic addressed to it; the
                   rest of the world never reaches the decoy (frozen).
  isolation        Liu, Jajodia, McCollum, JCS 2000.  The suspicious user
                   works on an isolated version that keeps receiving the
                   main version's updates; its own writes stay isolated.
  cheater pool     industry practice (e.g. Fall Guys' "cheater island"):
                   contain the closure inferred from interactions.
  polyinstantiation  Jajodia & Sandhu, S&P 1990 (cover stories): each
                   principal sees its own version of contained accounts'
                   tuples -- view export without write semantics.
  taint            dynamic value-flow closure (ours, intermediate).
  ours             view export + copy-on-write migration with commit-time
                   recheck (Theorem 17, Lemma 21).

Metrics per setting: live detection by the ring's pooled time-resolved
distinguisher; "some coalition" = Lemma 21's invariant broken (a split
that a coalition containing the diverged account would see); ring recall;
honest collateral; fake-success rate of the exploit retry; Σ-audits.
"""

from __future__ import annotations

from .shadow import interaction_closure
from .shadow_eval import run_incident

BASELINES = (
    ("honey-patch [Araujo'14]", {"policy": "singleton", "mirror_all": False}),
    ("isolation [Liu-Jajodia'00]", {"policy": "singleton"}),
    ("cheater pool, interaction>=2", {"policy": interaction_closure(2)}),
    ("polyinstantiation [Jajodia-Sandhu'90]", {"policy": "singleton", "export": True}),
    ("taint closure (2 hops)", {"policy": "singleton", "taint_hops": 2}),
    ("ours: export + migrate", {"policy": "singleton", "export": True, "migrate": True}),
)

SETTINGS = ((12, 0.8), (12, 0.3), (48, 0.8), (48, 0.3))


def comparison_sweep(runs: int = 30, settings=SETTINGS, baselines=BASELINES) -> list[dict]:
    rows = []
    for honest, bias in settings:
        for name, kw in baselines:
            res = [run_incident(s, honest=honest, bias=bias, funnel=3, audit_mirror=True, **kw)
                   for s in range(runs)]
            n = len(res)
            rows.append({
                "baseline": name, "honest": honest, "bias": bias, "runs": n,
                "flagged": sum(r.flagged for r in res) / n,
                "live_detected": sum(r.extra["live_detected"] for r in res) / n,
                # the ring's own pooled distinguisher, or a split on a non-contained
                # account (Lemma 21) that a coalition including that account sees
                "some_coalition_detects": sum(bool(r.extra["mirror_violations"]) or r.extra["live_detected"]
                                              for r in res) / n,
                "ring_recall": sum(r.ring_recall for r in res) / n,
                "collateral": sum(r.collateral for r in res) / n,
                "collateral_frac": sum(r.collateral for r in res) / n / honest,
                "fake_success": sum(r.retry_paid_twice for r in res) / n,
                "audits": sum(r.audit_R + r.audit_S for r in res),
            })
    return rows
