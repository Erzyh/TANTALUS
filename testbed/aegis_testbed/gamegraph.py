"""Trace-driven runs of the full router on real game interaction graphs.

``realtrace.py`` replays stablecoin transfers because no public game trade log
was at hand.  This module does the same on two public game datasets, each
fetched by hand into ``testbed/data`` and not redistributed:

* Travian (browser MMO, one server, Dec 2009): player-to-player trades and
  in-game messages, 30 daily GraphML slices with a Unix time per edge.
  Hajibagheri et al., SBP 2015.  No cheat labels, so flagged accounts are
  activity-weighted random senders, as on tgbl-coin.
* Alien Worlds (WAX, 1 Mar--1 Apr 2026): TLM token transfers and NFT
  transfers, with 3,440 accounts confirmed as bots by two annotators.
  Jeong, Choi and Yoon, AFT 2026 (CC0).  Flagged accounts are confirmed
  bots, at the time of one of their own transfers; random human senders
  are run for comparison.

Every edge is issued as one transfer request, as in ``realtrace.replay``.

    python -m aegis_testbed.gamegraph travian 200
    python -m aegis_testbed.gamegraph alienworlds 200
"""

from __future__ import annotations

import csv
import glob
import json
import os
import random
import re
import sys
from datetime import datetime, timezone

import numpy as np

from .realgraph import closure, degrees
from .realtrace import replay

DATA = os.path.join(os.path.dirname(__file__), "..", "data")
_EDGE = re.compile(r'<edge source="([^"]+)" target="([^"]+)">\s*<data key="edgetime">(\d+)</data>')


def _pack(rows: list[tuple[int, str, str]]) -> dict:
    rows.sort(key=lambda r: r[0])
    ids: dict[str, int] = {}
    src = np.fromiter((ids.setdefault(r[1], len(ids)) for r in rows), dtype=np.int32, count=len(rows))
    dst = np.fromiter((ids.setdefault(r[2], len(ids)) for r in rows), dtype=np.int32, count=len(rows))
    return {"ts": np.fromiter((r[0] for r in rows), dtype=np.int64, count=len(rows)), "src": src, "dst": dst,
            "n_nodes": np.array([len(ids)]), "names": list(ids)}


def load_travian(layers=("trades",)) -> dict:
    rows = []
    for layer in layers:
        for path in glob.glob(os.path.join(DATA, "travian", layer, "*.graphml")):
            with open(path, encoding="utf-8") as f:
                for s, d, t in _EDGE.findall(f.read()):
                    if s != d:
                        rows.append((int(t), s, d))
    return _pack(rows)


def load_alienworlds(files=("tlm_transfers", "nft_transfers")) -> dict:
    rows = []
    for name in files:
        with open(os.path.join(DATA, "alienworlds", name + ".csv"), encoding="utf-8", newline="") as f:
            for r in csv.DictReader(f):
                if r["from"] and r["to"] and r["from"] != r["to"]:
                    t = datetime.strptime(r["time"][:19], "%Y-%m-%dT%H:%M:%S").replace(tzinfo=timezone.utc)
                    rows.append((int(t.timestamp()), r["from"], r["to"]))
    return _pack(rows)


def alienworlds_labels() -> tuple[set[str], set[str]]:
    bots, humans = set(), set()
    with open(os.path.join(DATA, "alienworlds", "final_label.csv"), encoding="utf-8", newline="") as f:
        for r in csv.DictReader(f):
            if r["game"] == "alien_worlds":
                (bots if r["final_label"] == "1" else humans).add(r["account"])
    return bots, humans


def summary(g: dict) -> dict:
    deg = np.sort(degrees(g))[::-1]
    return {"edges": int(len(g["ts"])), "nodes": int(g["n_nodes"][0]),
            "days": float((g["ts"][-1] - g["ts"][0]) / 86400),
            "top20_edge_share": float(deg[:20].sum() / deg.sum()),
            "top100_edge_share": float(deg[:100].sum() / deg.sum())}


def pick_senders(g: dict, n: int, rng: random.Random, allowed: np.ndarray | None = None) -> list[tuple[int, int]]:
    """(account, time) of n random transfers whose sender is allowed: activity-weighted flags."""
    ts = g["ts"]
    lo_i, hi_i = np.searchsorted(ts, [ts[len(ts) // 10], ts[-len(ts) // 10]])  # stay away from the ends
    idx = np.arange(lo_i, hi_i)
    if allowed is not None:
        idx = idx[allowed[g["src"][lo_i:hi_i]]]
    if len(idx) == 0:
        return []
    return [(int(g["src"][e]), int(ts[e])) for e in (int(idx[rng.randrange(len(idx))]) for _ in range(n))]


def pick_distinct(g: dict, allowed: np.ndarray, rng: random.Random, n: int | None = None) -> list[tuple[int, int]]:
    """One flag per distinct allowed sender, at its first transfer away from the ends
    of the trace; a random sample of n of them when n is given."""
    ts = g["ts"]
    lo_i, hi_i = np.searchsorted(ts, [ts[len(ts) // 10], ts[-len(ts) // 10]])
    first: dict[int, int] = {}
    for e in range(int(lo_i), int(hi_i)):
        a = int(g["src"][e])
        if allowed[a] and a not in first:
            first[a] = int(ts[e])
    picks = sorted(first.items())
    if n is not None and len(picks) > n:
        picks = rng.sample(picks, n)
    return picks


def study(g: dict, picks: list[tuple[int, int]], label: str, horizons=(3600, 6 * 3600, 86400),
          service_top=(0, 100), warm: int = 3600, full: int = 40) -> list[dict]:
    """Closure size for every pick, and the full router on the first ``full`` picks."""
    ts = g["ts"]
    order = np.argsort(-degrees(g))
    rows = []
    for top in service_top:
        service = np.zeros(int(g["n_nodes"][0]), dtype=bool)
        service[order[:top]] = True
        use = [(a, t0) for a, t0 in picks if not service[a]]
        for horizon in horizons:
            sizes, shares, act = [], [], []
            for a, t0 in use:
                lo, hi = np.searchsorted(ts, [t0, t0 + horizon])
                size, active = closure(g, a, t0, horizon, None, service, int(lo), int(hi))
                sizes.append(size); shares.append(size / max(active, 1)); act.append(active)
            res = [replay(g, a, t0, horizon, warm, set(order[:top].tolist())) for a, t0 in use[:full]]
            row = {
                "flagged": label, "service_top": top, "horizon_h": horizon / 3600, "runs": len(use),
                "median_migrated": float(np.median(sizes)), "p90_migrated": float(np.percentile(sizes, 90)),
                "median_share": float(np.median(shares)), "p90_share": float(np.percentile(shares, 90)),
                "mean_share": float(np.mean(shares)), "median_active": float(np.median(act)),
                "router_runs": len(res),
                "router_median_migrated": float(np.median([r["migrated"] for r in res])) if res else None,
                "router_median_share": float(np.median([r["collateral_frac"] for r in res])) if res else None,
                "router_violations": sum(r["violations"] for r in res), "router_checks": sum(r["checks"] for r in res),
                "router_outcome_divergences": sum(r["outcome_divergences"] for r in res),
                "router_median_us_per_request": float(np.median([r["us_per_request"] for r in res])) if res else None,
            }
            rows.append(row)
            print(row, flush=True)
    return rows


def main(which: str, n: int) -> None:
    rng = random.Random(0)
    out: dict = {}
    if which == "travian":
        for layers in (("trades",), ("trades", "messages")):
            g = load_travian(layers)
            key = "+".join(layers)
            out[key] = {"summary": summary(g),
                        "rows": study(g, pick_senders(g, n, rng), "random sender", service_top=(0,))}
    else:
        g = load_alienworlds()
        bots, humans = alienworlds_labels()
        names = g["names"]
        is_bot = np.array([x in bots for x in names])
        is_human = np.array([x in humans for x in names])
        out["summary"] = dict(summary(g), labelled_bots_in_graph=int(is_bot.sum()),
                              labelled_humans_in_graph=int(is_human.sum()))
        print(out["summary"], flush=True)
        # The labels mark automated accounts, and the busiest of them are system contracts
        # (the mining contract, exchanges, marketplaces).  Those fall into the service set by
        # degree, as on tgbl-coin, so each remaining bot is flagged once, at its first transfer.
        out["rows"] = (study(g, pick_distinct(g, is_bot, rng), "labelled bot", service_top=(20, 100, 1000))
                       + study(g, pick_distinct(g, is_human, rng, n), "labelled human", service_top=(20, 100, 1000),
                               full=0))
        # With no account exempt: every labelled bot, closure sizes only.
        out["rows_no_exemption"] = study(g, pick_distinct(g, is_bot, rng), "labelled bot", service_top=(0,), full=0)
    path = os.path.join(os.path.dirname(__file__), "..", f"gamegraph_{which}.json")
    with open(path, "w") as f:
        json.dump(out, f, indent=1)
    print("wrote", os.path.normpath(path))


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 200)
