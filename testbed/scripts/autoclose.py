"""A size rule that closes an incident early, against the racing probes and against ordinary incidents.

    python scripts/autoclose.py [seeds]

Every incident runs to its end under TANTALUS while the time at which each account enters C is
recorded (in requests served).  Two rules are then applied to the record, "close when C holds k
accounts" and "close at the m-th violation the gate admits": an incident is a deterministic run, so its state at the closing time is the state the
rule would have closed on.  The defender cannot tell coalition members from other accounts, so
k counts every account in C.

Written to autoclose_results.json: per setting and k, the share of incidents the rule closes,
the honest accounts in C at the close, the coalition members in C, the first violations the gate
has admitted by then, and the share of the incident (requests after the first flag) observed.
"""
import json
import statistics
import sys

from aegis_testbed import shadow_eval
from aegis_testbed.equiv import CANARY_FLAWS, TANTALUS
from aegis_testbed.shadow import ShadowRouter
from aegis_testbed.shadow_eval import R_FLAWS, run_incident


class Recording(ShadowRouter):
    def _note(self, cid, kind):
        if not hasattr(self, "events"):
            self.events = []
        self.events.append((self.stats["requests"], cid, kind))

    def flag(self, cid, reasons):
        new = cid not in self.shadowed
        out = super().flag(cid, reasons)
        self._note(cid, "flag" if new else "reflag")
        return out

    def join(self, cid, depth):
        new = cid not in self.shadowed
        super().join(cid, depth)
        if new:
            self._note(cid, "join")


shadow_eval.ShadowRouter = Recording
KS = (5, 6, 8, 12, 16, None)
MS = (2, 3, 4, 6)  # close at the m-th violation the gate admits
raw = []


def one(seed, canary, honest, bias, post):
    final = []
    run_incident(seed, honest=honest, pre=20, post=post, bias=bias, funnel=1 if canary else 3,
                 canary=[] if canary else None, flaws=CANARY_FLAWS if canary else R_FLAWS,
                 final=final, **TANTALUS)
    router = final[1]
    return getattr(router, "events", []), router.stats["requests"]


def apply(events, end, k, m=None):
    """State when C first holds k accounts (or at the end)."""
    if not events:
        return None
    start = events[0][0]
    members, flags, closed_at, viol = set(), 0, None, 0
    for t, cid, kind in events:
        if kind != "reflag":
            members.add(cid)
        if kind == "flag":
            flags += 1
        viol += kind != "join"
        if (k is not None and len(members) >= k) or (m is not None and viol >= m):
            closed_at = t
            break
    t = closed_at if closed_at is not None else end
    return {"closed": closed_at is not None,
            "honest": sum(1 for c in members if c.startswith("h")),
            "ring": sum(1 for c in members if c.startswith("x")),
            "flags": flags,
            "observed": (t - start) / max(1, end - start)}


def study(seeds):
    rows = []
    settings = [(True, 12, 0.8, 10), (True, 12, 0.3, 10), (True, 48, 0.8, 10), (True, 48, 0.3, 10),
                (False, 12, 0.3, 10), (False, 48, 0.3, 10), (False, 48, 0.3, 40), (False, 192, 0.3, 40)]
    for canary, honest, bias, post in settings:
        runs = [one(s, canary, honest, bias, post) for s in range(seeds)]
        raw.append({"probes": canary, "honest": honest, "bias": bias, "post": post, "runs": runs})
        for k, m in [(k, None) for k in KS] + [(None, m) for m in MS]:
            res = [x for x in (apply(ev, end, k, m) for ev, end in runs) if x]
            n = len(res)
            row = {"probes": canary, "honest": honest, "bias": bias, "post": post, "k": k, "violations": m, "incidents": n,
                   "closed": sum(x["closed"] for x in res) / n,
                   "honest_frac": sum(x["honest"] for x in res) / n / honest,
                   "ring_in_C": sum(x["ring"] for x in res) / n,
                   "flags": sum(x["flags"] for x in res) / n,
                   "observed": sum(x["observed"] for x in res) / n,
                   "observed_median": statistics.median(x["observed"] for x in res)}
            rows.append(row)
            print("autoclose", row, flush=True)
    return rows


if __name__ == "__main__":
    seeds = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    json.dump(study(seeds), open("autoclose_results.json", "w"), indent=1)
    json.dump(raw, open("autoclose_events.json", "w"))
