"""Statistical distinguishers: does anything a coalition observes differ in
*distribution* between the null and the contained world?

Theorem 4 shows that each contained transcript is realizable by one
execution of the server.  It says nothing about frequencies: migration,
validation reroutes or a different mix of trading partners could shift how
often a coalition's requests fail, how fast its members' gold grows, or what
the board looks like.  This module trains classifiers on features computed
only from what the ring observes (its members' request outcomes, the
profiles they read, the board, the mail among them) and reports their
cross-validated AUC against the null world.  Prior designs serve as
positive controls: if the features carry the split, the classifier must
find it there.
"""

from __future__ import annotations

import random
from collections import Counter

import numpy as np

from .shadow import interaction_closure
from .shadow_eval import run_incident

METHODS = ("vendor_sell", "mail_send", "mail_claim", "auction_list", "auction_buyout", "auction_cancel",
           "trade_simple")
RING = ("x0", "x1", "x2", "x3")

CONDITIONS = {
    "null": {"control": True},
    "TANTALUS": {"export": True, "migrate": True},
    "isolation": {},
    "polyinstantiation": {"export": True},
    "inferred pool": {"policy": interaction_closure(2)},
}


def features(seed: int, cond: dict, honest: int) -> list[float]:
    log, out = [], []
    run_incident(seed, honest=honest, pre=20, post=10, bias=0.3, funnel=3, log=log, outcomes=out, **cond)
    f: list[float] = []
    # request outcomes of the ring, by member group and method
    for group in (("x0",), RING[1:]):
        rows = [o for o in out if o[1] in group]
        for m in METHODS:
            sel = [o[3] for o in rows if o[2] == m]
            f += [len(sel), (sum(sel) / len(sel)) if sel else 0.5]
        f.append(len(rows))
    # what the members read: gold of every member over time, view changes, board, mail
    by_member = {m: [e for e in log if e[1] == m] for m in RING}
    for m in RING:
        es = by_member[m]
        golds = [[v[1] if v else 0 for _, v in e[2]] for e in es]
        if golds:
            g = np.array(golds, dtype=float)
            f += list(g[-1]) + list(g.mean(axis=0)) + [float(np.abs(np.diff(g, axis=0)).sum()) if len(g) > 1 else 0.0]
        else:
            f += [0.0] * 9
        boards = [len(e[4]) for e in es] or [0]
        sellers = [len({b[0] for b in e[4]}) for e in es] or [0]
        mail = [sum(len(v) for _, v in e[5]) for e in es] or [0]
        f += [float(np.mean(boards)), float(boards[-1]), float(np.mean(sellers)), float(np.mean(mail)),
              float(len({e[2] for e in es}))]
    return f


def _cv_auc(X: np.ndarray, y: np.ndarray, model: str, groups: np.ndarray, seed: int = 0) -> np.ndarray:
    """Out-of-fold scores.  Folds keep a seed's null and contained run together:
    the two share their pre-flag history, and splitting the pair would let a
    model memorise one and mislabel its twin."""
    from sklearn.ensemble import HistGradientBoostingClassifier
    from sklearn.linear_model import LogisticRegression
    from sklearn.model_selection import GroupKFold
    from sklearn.pipeline import make_pipeline
    from sklearn.preprocessing import StandardScaler
    oof = np.zeros(len(y))
    for tr, te in GroupKFold(5).split(X, y, groups):
        clf = (make_pipeline(StandardScaler(), LogisticRegression(max_iter=5000, C=1.0)) if model == "logistic"
               else HistGradientBoostingClassifier(max_iter=200, learning_rate=0.05, random_state=seed))
        clf.fit(X[tr], y[tr])
        oof[te] = clf.predict_proba(X[te])[:, 1]
    return oof


def _auc_ci(y: np.ndarray, p: np.ndarray, n_boot: int = 2000, seed: int = 0) -> tuple[float, float, float, float]:
    from sklearn.metrics import roc_auc_score
    rng = np.random.default_rng(seed)
    a = roc_auc_score(y, p)
    bs = []
    for _ in range(n_boot):
        i = rng.integers(0, len(y), len(y))
        if len(set(y[i])) == 2:
            bs.append(roc_auc_score(y[i], p[i]))
    bs = np.sort(bs)
    return a, float(bs[int(0.025 * len(bs))]), float(bs[int(0.975 * len(bs)) - 1]), float(bs[int(0.95 * len(bs)) - 1])


def study(seeds: int = 200, honest_sizes=(12, 48)) -> list[dict]:
    rows = []
    for honest in honest_sizes:
        feats = {c: np.array([features(s, kw, honest) for s in range(seeds)]) for c, kw in CONDITIONS.items()}
        for c in CONDITIONS:
            if c == "null":
                continue
            X = np.vstack([feats["null"], feats[c]])
            y = np.array([0] * seeds + [1] * seeds)
            for model in ("logistic", "boosting"):
                groups = np.array(list(range(seeds)) * 2)
                a, lo, hi, up = _auc_ci(y, _cv_auc(X, y, model, groups))
                rows.append({"honest": honest, "condition": c, "model": model, "n": seeds,
                             "auc": a, "ci95": [lo, hi], "upper95_one_sided": up})
                print("statdist", rows[-1], flush=True)
    return rows
