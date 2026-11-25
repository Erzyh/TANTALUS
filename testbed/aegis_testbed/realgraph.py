"""Collateral of export + copy-on-write migration on a real value-flow graph.

Theorem 18 says the accounts a coalition-agnostic, zero-advantage mechanism
must move into S are exactly the cross-world write closure: everyone who,
after the flag, receives value from an already-moved account (time-
respecting forward reachability), plus callers of two-party trades.  On a
transfer graph that closure is the *temporal out-component* of the flagged
account.  This module measures its size on TGB ``tgbl-coin`` (ERC-20
stablecoin transfers, Apr--Nov 2022; CC BY-NC; fetched by fetch_data.sh,
not redistributed).

Service accounts (exchanges, routers, bridges -- the analogue of a game's
vendor and auction house, which are mirrored infrastructure, not players)
are excluded from migration by a degree threshold; the analysis reports
the sensitivity to that threshold.
"""

from __future__ import annotations

import os
import random
import zipfile
from collections import Counter

import numpy as np

DATA = os.path.join(os.path.dirname(__file__), "..", "data", "tgb")
ZIP = os.path.join(DATA, "tgbl-coin-v2.zip")
CACHE = os.path.join(DATA, "coin.npz")


def load_coin() -> dict:
    """(ts, src, dst) as int arrays sorted by time; cached as npz."""
    if os.path.exists(CACHE):
        z = np.load(CACHE)
        return {k: z[k] for k in z.files}
    import pyarrow as pa
    import pyarrow.compute as pc
    from pyarrow import csv as pacsv
    # the header names 5 columns, the rows carry 4 (ts, src, dst, amount)
    with zipfile.ZipFile(ZIP) as zf, zf.open("tgbl-coin_edgelist_v2.csv") as f:
        t = pacsv.read_csv(f, read_options=pacsv.ReadOptions(skip_rows=1, column_names=["ts", "src", "dst", "amt"]),
                           convert_options=pacsv.ConvertOptions(include_columns=["ts", "src", "dst"],
                                                                column_types={"ts": pa.int64()}))
    both = pa.chunked_array(t["src"].chunks + t["dst"].chunks)
    enc = pc.dictionary_encode(both).combine_chunks()
    codes = enc.indices.to_numpy()
    uniques = enc.dictionary
    n = t.num_rows
    ts_np = t["ts"].to_numpy()
    order = np.argsort(ts_np, kind="stable")
    out = {
        "ts": ts_np[order],
        "src": codes[:n].astype(np.int32)[order],
        "dst": codes[n:].astype(np.int32)[order],
        "n_nodes": np.array([len(uniques)]),
    }
    np.savez(CACHE, **out)
    return out


def degrees(g: dict) -> np.ndarray:
    n = int(g["n_nodes"][0])
    return np.bincount(g["src"], minlength=n) + np.bincount(g["dst"], minlength=n)


def closure(g: dict, seed: int, t0: int, horizon: int, hops: int | None, service: np.ndarray,
            lo: int, hi: int) -> tuple[int, int]:
    """Size of the migration closure of ``seed`` flagged at t0 after ``horizon``
    seconds, and the number of non-service accounts active in that window.
    lo/hi: edge index range of [t0, t0 + horizon)."""
    src, dst = g["src"][lo:hi], g["dst"][lo:hi]
    depth = {seed: 0}
    lim = hops if hops is not None else 1 << 30
    for s, d in zip(src.tolist(), dst.tolist()):
        ds = depth.get(s)
        if ds is not None and ds < lim and d not in depth and not service[d]:
            depth[d] = ds + 1
    active = np.unique(np.concatenate([src, dst]))
    active = int((~service[active]).sum())
    return len(depth) - 1, active


def collateral_study(seeds: int = 100, horizons=(3600, 6 * 3600, 86400, 3 * 86400),
                     hops_list=(1, 2, None), service_top=(0, 100, 1000), rng_seed: int = 0) -> list[dict]:
    g = load_coin()
    ts = g["ts"]
    deg = degrees(g)
    order = np.argsort(-deg)
    rng = random.Random(rng_seed)
    t_lo, t_hi = ts[len(ts) // 10], ts[-len(ts) // 10]  # stay away from the ends
    lo_i, hi_i = np.searchsorted(ts, [t_lo, t_hi])
    picks = []
    while len(picks) < seeds:  # flagged accounts: senders of random transfers (activity-weighted)
        e = rng.randrange(lo_i, hi_i)
        picks.append((int(g["src"][e]), int(ts[e])))
    rows = []
    for top in service_top:
        service = np.zeros(len(deg), dtype=bool)
        service[order[:top]] = True
        for horizon in horizons:
            for hops in hops_list:
                sizes, shares = [], []
                for seed, t0 in picks:
                    if service[seed]:
                        continue
                    lo, hi = np.searchsorted(ts, [t0, t0 + horizon])
                    size, active = closure(g, seed, t0, horizon, hops, service, int(lo), int(hi))
                    sizes.append(size)
                    shares.append(size / max(active, 1))
                a = np.array(sizes)
                rows.append({
                    "service_top": top, "horizon_h": horizon / 3600, "hops": hops if hops is not None else "inf",
                    "seeds": len(a), "median": float(np.median(a)), "p90": float(np.percentile(a, 90)),
                    "mean_share": float(np.mean(shares)), "median_share": float(np.median(shares)),
                    "p90_share": float(np.percentile(shares, 90)),
                })
    return rows


def graph_summary() -> dict:
    g = load_coin()
    deg = degrees(g)
    return {"edges": int(len(g["ts"])), "nodes": int(g["n_nodes"][0]),
            "days": float((g["ts"][-1] - g["ts"][0]) / 86400),
            "top100_edge_share": float(np.sort(deg)[::-1][:100].sum() / deg.sum())}
