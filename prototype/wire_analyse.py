"""Compare what the real client received in the null world and under containment.

Content: for every seed and round, the ordered list of commands (id and payload bytes)
the server sent, after transport framing is removed.  Arrival times are not part of the
content; the marker that ends a round carries a wall-clock stamp and is compared by id.
Timing: the arrival times of the round markers, and the server's own time per round.
"""

from __future__ import annotations

import glob
import json
import os
from collections import Counter

import numpy as np

import run_wire as w

EXPLOIT_ROUND = 10
# Sent by the engine on its own clock, not by the incident: the time of day and the map
# blocks of the empty area around the client.  Two runs of one world place them in
# different rounds, so they are compared per seed as a multiset of payloads.
ASYNC = (0x29, 0x20)
ZSTD_MAGIC = bytes([0x28, 0xB5, 0x2F, 0xFD])


def content(a: dict, b: dict) -> dict:
    out = {"seeds": 0, "rounds": 0, "rounds_identical": 0, "commands": 0, "bytes": 0, "commands_differ": 0,
           "seeds_identical": 0, "async_commands": 0, "async_seeds_identical": 0,
           "differ_by_command": Counter(), "first_differing_round": []}
    for seed in sorted(set(a["by_seed"]) & set(b["by_seed"])):
        ra, rb = a["by_seed"][seed], b["by_seed"][seed]
        out["seeds"] += 1
        clean = len(ra) == len(rb)
        first = None
        ax = Counter((c, p) for x in ra for _, c, p in x if c in ASYNC)
        ay = Counter((c, p) for y in rb for _, c, p in y if c in ASYNC)
        out["async_commands"] += sum(ax.values())
        out["async_seeds_identical"] += ax == ay
        for i, (x, y) in enumerate(zip(ra, rb)):
            cx = [(c, p) for _, c, p in x if c not in ASYNC]
            cy = [(c, p) for _, c, p in y if c not in ASYNC]
            out["rounds"] += 1
            out["commands"] += len(cx)
            out["bytes"] += sum(2 + len(p) for _, p in cx)
            if cx == cy:
                out["rounds_identical"] += 1
                continue
            clean = False
            first = first or i + 1
            diff = (Counter(cx) - Counter(cy)) + (Counter(cy) - Counter(cx))
            out["commands_differ"] += sum(diff.values())
            for (c, _), n in diff.items():
                out["differ_by_command"][hex(c)] += n
        out["seeds_identical"] += clean
        if first:
            out["first_differing_round"].append(first)
    out["differ_by_command"] = dict(out["differ_by_command"])
    fd = out.pop("first_differing_round")
    out["median_first_differing_round"] = float(np.median(fd)) if fd else None
    return out


def intervals(d: dict) -> dict[int, np.ndarray]:
    """Per seed, the time between consecutive round markers, in milliseconds."""
    return {s: np.diff([r[-1][0] for r in rounds]) * 1000 for s, rounds in d["by_seed"].items() if len(rounds) == 30}


def auc(x, y) -> float:
    """P(a draw from y exceeds a draw from x), ties counted half."""
    x, y = np.asarray(x, float), np.asarray(y, float)
    allv = np.concatenate([x, y])
    order = allv.argsort(kind="mergesort")
    ranks = np.empty(len(allv))
    sv = allv[order]
    i = 0
    while i < len(sv):
        j = i
        while j + 1 < len(sv) and sv[j + 1] == sv[i]:
            j += 1
        ranks[order[i:j + 1]] = (i + j) / 2 + 1
        i = j + 1
    return float((ranks[len(x):].sum() - len(y) * (len(y) + 1) / 2) / (len(x) * len(y)))


def boot_auc(x, y, rng, n=2000) -> tuple[float, float, float]:
    x, y = np.asarray(x), np.asarray(y)
    vals = [auc(rng.choice(x, len(x)), rng.choice(y, len(y))) for _ in range(n)]
    return auc(x, y), float(np.percentile(vals, 2.5)), float(np.percentile(vals, 97.5))


def features(iv: np.ndarray) -> list[float]:
    pre, post = iv[:EXPLOIT_ROUND - 1], iv[EXPLOIT_ROUND - 1:]
    f = []
    for part in (pre, post):
        f += [part.mean(), part.std(), np.median(part), np.percentile(part, 90), part.max(), part.min()]
    return f + [post.mean() - pre.mean()]


def classifier_auc(neg: list[np.ndarray], pos: list[np.ndarray], groups: list[int]) -> float | None:
    try:
        from sklearn.linear_model import LogisticRegression
        from sklearn.model_selection import GroupKFold
        from sklearn.pipeline import make_pipeline
        from sklearn.preprocessing import StandardScaler
    except ImportError:
        return None
    X = np.array([features(v) for v in neg + pos])
    y = np.array([0] * len(neg) + [1] * len(pos))
    scores = np.zeros(len(y))
    for tr, te in GroupKFold(len(set(groups))).split(X, y, groups):
        m = make_pipeline(StandardScaler(), LogisticRegression(max_iter=2000)).fit(X[tr], y[tr])
        scores[te] = m.predict_proba(X[te])[:, 1]
    return auc(scores[y == 0], scores[y == 1])


def timing(negs: list[dict], poss: list[dict], rng) -> dict:
    """negs[k] and poss[k] ran the same seeds; incidents are the units."""
    # a block is the sessions that ran one set of seeds back to back; the classifier is
    # tested on a block it has not seen, so it cannot learn one session's own jitter
    nv, pv, groups_n, groups_p = [], [], [], []
    for d in negs:
        for s, v in intervals(d).items():
            nv.append(v); groups_n.append(d["first_seed"])
    for d in poss:
        for s, v in intervals(d).items():
            pv.append(v); groups_p.append(d["first_seed"])
    post_n = np.concatenate([v[EXPLOIT_ROUND - 1:] for v in nv])
    post_p = np.concatenate([v[EXPLOIT_ROUND - 1:] for v in pv])
    mean_n = [v[EXPLOIT_ROUND - 1:].mean() for v in nv]
    mean_p = [v[EXPLOIT_ROUND - 1:].mean() for v in pv]
    a, lo, hi = boot_auc(mean_n, mean_p, rng)
    return {"incidents": [len(nv), len(pv)], "intervals": [int(len(post_n)), int(len(post_p))],
            "interval_ms_median": [float(np.median(post_n)), float(np.median(post_p))],
            "interval_ms_mean": [float(post_n.mean()), float(post_p.mean())],
            "interval_ms_sd": [float(post_n.std()), float(post_p.std())],
            "auc_incident_mean": a, "auc_incident_mean_ci": [lo, hi],
            "auc_single_interval": auc(post_n, post_p),
            "auc_classifier_cv": classifier_auc(nv, pv, groups_n + groups_p)}


def server_time(ds: list[dict]) -> dict:
    us = [r["act_us"] for d in ds for r in d["result"]["wire"]["rounds"] if r["after"]]
    whole = [r["round_us"] for d in ds for r in d["result"]["wire"]["rounds"] if r["after"]]
    return {"rounds": len(us), "median_us": float(np.median(us)), "mean_us": float(np.mean(us)),
            "p99_us": float(np.percentile(us, 99)), "max_us": float(np.max(us)),
            "round_median_us": float(np.median(whole)), "round_mean_us": float(np.mean(whole)),
            "round_p99_us": float(np.percentile(whole, 99)), "round_max_us": float(np.max(whole))}


def broadcast(a: dict, b: dict) -> dict:
    """In-range control.  The engine sends map blocks with their node metadata, chest
    inventories included, to every client in range.  Per seed, compare the chest contents
    in the last send of the block that holds the market chests."""
    import re
    import struct
    import zstandard

    def last(d: dict, seed: int):
        out = None
        for rnd in d["by_seed"][seed]:
            for _, c, p in rnd:
                if c == 0x20 and struct.unpack(">hhh", p[:6]) == (0, 0, 0):
                    raw = zstandard.ZstdDecompressor().decompressobj().decompress(p[p.find(ZSTD_MAGIC):])
                    out = re.findall(rb"List main 32\nWidth 0\n(.*?)EndInventoryList", raw, re.S)
        return out

    seeds = sorted(set(a["by_seed"]) & set(b["by_seed"]))
    return {"seeds": len(seeds), "last_broadcast_equal": sum(last(a, s) == last(b, s) for s in seeds)}


def merge(rows: list[dict]) -> dict:
    out: dict = {}
    for r in rows:
        for k, v in r.items():
            if isinstance(v, dict):
                c = out.setdefault(k, Counter()); c.update(v)
            elif isinstance(v, (int, float)) and k != "median_first_differing_round":
                out[k] = out.get(k, 0) + v
    for k, v in out.items():
        if isinstance(v, Counter):
            out[k] = dict(v)
    return out


def main() -> None:
    rng = np.random.default_rng(0)
    tags = sorted(os.path.basename(p)[:-4] for p in glob.glob(os.path.join(w.OUT, "*.pkl")))
    data = {t: w.load(t) for t in tags}
    out: dict = {}
    for acct in sorted({t.split("_")[0] for t in tags}):
        ks = sorted(int(t.rsplit("_", 1)[1]) for t in tags if t.startswith(f"{acct}_tantalus_"))
        if not ks:
            continue
        na = [data[f"{acct}_null_a{k}"] for k in ks]
        nb = [data[f"{acct}_null_b{k}"] for k in ks]
        ta = [data[f"{acct}_tantalus_{k}"] for k in ks]
        row = {
            "sessions": len(ks),
            "content_null_vs_tantalus": merge([content(a, t) for a, t in zip(na, ta)]),
            "content_null_vs_null": merge([content(a, b) for a, b in zip(na, nb)]),
            "timing_null_vs_tantalus": timing(na + nb, ta, rng),
            "timing_null_vs_null": timing(na, nb, rng),
            "server_null": server_time(na + nb), "server_tantalus": server_time(ta),
            "contained_rounds_tantalus": sum(r["contained"] for d in ta for r in d["result"]["wire"]["rounds"]),
            "datagrams_to_client": sum(1 for d in na + nb + ta for _, dr, _ in d["packets"] if dr == 1),
        }
        iso = data.get(f"{acct}_isolation_0")
        if iso:
            row["content_null_vs_isolation"] = content(na[0], iso)
        if f"{acct}_near_null" in data:
            near = {k: data[f"{acct}_near_{k}"] for k in ("null", "nullb", "tantalus")}
            row["near_broadcast_null_vs_null"] = broadcast(near["null"], near["nullb"])
            row["near_broadcast_null_vs_tantalus"] = broadcast(near["null"], near["tantalus"])
        out[acct] = row
        print(acct, json.dumps(row, indent=1))
    with open(os.path.join(w.HERE, "wire_results.json"), "w") as f:
        json.dump(out, f, indent=1)


if __name__ == "__main__":
    main()
