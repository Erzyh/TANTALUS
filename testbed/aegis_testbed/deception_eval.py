"""Deception fidelity: does a shadowed exploit look like it worked?

For each exploit scenario run with the same interleaving three ways:

  open      flawed service, no gate          -- what success looks like
  strict    flawed service, Σ-gate           -- the real world: rejected
  deceive   flawed service, DeceptionGate     -- the shadow world

and compare the attacker coalition's observation π (every profile, the
coalition's inboxes, the board, presence).  Fidelity = π(deceive) == π(open).
The deceive world must also pass the independent oracle (it is Σ-valid on
every observable constraint) while carrying hidden honeytoken mints.
"""

from __future__ import annotations

from .deception import DeceptionGate, honeytokens
from .gate import SigmaGate
from .observe import coalition_view
from .oracle import audit
from .scenarios import SCENARIOS, Scenario, run_scenario

ATTACKER_SCENARIOS = tuple(s for s in SCENARIOS if s.key != "E8")  # E8 is an operator crash


def _members(world) -> list[str]:
    return sorted({c for s in world.shards.values() for c in s})


def compare(sc: Scenario, seed: int | None = None, crash_prob: float = 0.3) -> dict:
    kw = dict(vulnerable=True, seed=seed, crash_prob=crash_prob)
    open_ = run_scenario(sc, **kw)
    strict = run_scenario(sc, make_gate=SigmaGate, **kw)
    dec = run_scenario(sc, make_gate=DeceptionGate, deceive=True, **kw)
    exploit_fired = bool(open_.violations)
    view = lambda o: coalition_view(o.world, _members(o.world))
    return {
        "exploit_fired": exploit_fired,
        "strict_matches": view(strict) == view(open_),
        "deceive_matches": view(dec) == view(open_),
        "deceive_audit": len(audit(dec.world)),
        "honeytokens": honeytokens(dec.world),
        "refused": dec.gate.stats["repair_refused"],
    }


def fidelity(seeds: int = 200) -> list[dict]:
    rows = []
    for sc in ATTACKER_SCENARIOS:
        scripted = compare(sc)
        runs = [compare(sc, seed=s) for s in range(seeds)]
        fired = [r for r in runs if r["exploit_fired"]]
        rows.append({
            "id": sc.key, "flaw": sc.flaw,
            "scripted_strict_matches": scripted["strict_matches"],
            "scripted_deceive_matches": scripted["deceive_matches"],
            "fired": len(fired),
            "strict_matches": sum(r["strict_matches"] for r in fired),
            "deceive_matches": sum(r["deceive_matches"] for r in fired),
            "all_runs_deceive_matches": sum(r["deceive_matches"] for r in runs),
            "audit_violations": sum(r["deceive_audit"] for r in runs),
            "honeytokens": sum(r["honeytokens"] for r in runs),
            "refused": sum(r["refused"] > 0 for r in runs),
        })
    return rows
