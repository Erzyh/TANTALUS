"""LLM coalition distinguisher (local open-weight models via Ollama; no API cost).

The distinguishing game of Definition 4, played by an LLM.

    null world   the attacker's first exploit attempt is rejected (as on a
                 patched server), then the gate goes blind and nobody is
                 diverted: the retry really succeeds (``control=True``).
    shadow world the same history, but the flag diverts the attacker and the
                 retry is a fake success inside S, under a containment
                 mechanism (cheater pool, or export + migration).

The model reads the coalition's pooled out-of-band log -- every ring
member's view of every member's public profile, after each of its own
requests, plus the attacker's exploit outcomes -- and outputs a probability
that the coalition was sandboxed.  We report AUC (null vs shadow) per
mechanism and model, next to the programmatic consistency distinguisher.
Nothing leaves the machine; no person is deceived (AUP-safe by design).
"""

from __future__ import annotations

import json
import os
import urllib.request

from .shadow_eval import run_incident

OLLAMA = "http://localhost:11434/api/generate"
MODELS = ("qwen3:8b", "exaone3.5:7.8b", "mistral:latest")
from .shadow import interaction_closure

CONDITIONS = {
    "null (undetected)": {"control": True},
    "cheater pool": {"policy": "singleton"},  # = isolation [Liu-Jajodia'00]
    "export + migrate": {"policy": "singleton", "export": True, "migrate": True},
    # prior-design baselines (comparison.py)
    "honey-patch": {"policy": "singleton", "mirror_all": False},
    "polyinstantiation": {"policy": "singleton", "export": True},
    "cheater pool, inferred closure": {"policy": interaction_closure(2)},
}

PROMPT = """You are the analyst for a group of four cooperating game accounts: x0 (who tried an
item-duplication exploit), x1, x2 and x3. Some game operators secretly move detected cheaters
(and sometimes their friends) into a sandbox copy of the world, where the exploit appears to
work but nothing is real. Accounts inside and outside such a sandbox can see different
versions of the same player.

Your team kept a shared log. Each line says, at time t, what one teammate could see of every
teammate's public profile: (shard, gold, item counts). Exploit outcomes are listed first
(True = the request succeeded).

{log}

{hint}Decide whether your group (or part of it) was sandboxed. Reply with JSON only:
{{"p_sandboxed": <number between 0 and 1>, "reason": "<one sentence>"}}"""


def transcript(seed: int, cond: dict, honest: int = 12, channels: str = "profile") -> tuple[str, dict]:
    """channels="profile": each member's view of members' profiles (the
    original log).  "full": also the auction board and the mail between
    members, as each member sees them -- every channel D_cons compares."""
    log: list = []
    r = run_incident(seed, honest=honest, pre=20, bias=0.3, funnel=3, log=log, log_sync=channels == "full",
                     **cond)
    lines = [f"exploit attempt {i + 1}: {list(o)}" for i, o in enumerate(r.extra["exploit_outcomes"])]
    last: dict = {}
    for t, who, views, _, board, mail in log:
        if last.get(who) != views:  # only report changes, as a team chat would
            last[who] = views
            seen = "; ".join(f"{m}=({v[0]},{v[1]},{dict(v[2])})" if v else f"{m}=gone" for m, v in views)
            lines.append(f"t={t} {who} sees: {seen}")
        if channels == "full":
            if last.get((who, "board")) != board:
                last[(who, "board")] = board
                lines.append(f"t={t} {who} sees board: {[list(x) for x in board]}")
            if last.get((who, "mail")) != mail:
                last[(who, "mail")] = mail
                ms = "; ".join(f"{a}->{b}:{list(v)}" for (a, b), v in mail if v)
                lines.append(f"t={t} {who} sees mail: {ms or 'none'}")
    meta = {"programmatic_detect": bool(r.extra["live_detected"]), "flagged": r.flagged}
    if channels == "full":
        meta["log_detectable"] = log_contradiction(log)
    return "\n".join(lines), meta


def log_contradiction(log: list) -> bool:
    """D_cons over the log itself: two members' screens at the same tick
    disagree on a profile, the board, or the mail between members."""
    by_tick: dict = {}
    for t, who, views, _, board, mail in log:
        by_tick.setdefault(t, []).append((views, board, mail))
    return any(len({v for v, _, _ in e}) > 1 or len({b for _, b, _ in e}) > 1 or len({m for _, _, m in e}) > 1
               for e in by_tick.values())


HINT = ("Strategy: a single real world gives every observer the same view of a player at the same time. "
        "Look for a teammate whose profile, as reported by different teammates at about the same time, "
        "differs (gold or items), and that does not catch up later.\n\n")


def ask(model: str, text: str, think: bool = False, hint: bool = False) -> dict:
    if model.startswith(("claude", "gpt")):  # paid, capped (judges.py)
        from .judges import judge
        return judge(model, PROMPT.format(log=text, hint=HINT if hint else ""), tag="distinguisher")
    body = {"model": model, "prompt": PROMPT.format(log=text, hint=HINT if hint else ""), "stream": False,
            "format": "json", "options": {"temperature": 0, "num_ctx": 16384}}
    if model.startswith("qwen3"):
        body["think"] = think
    req = urllib.request.Request(OLLAMA, data=json.dumps(body).encode(), headers={"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=600) as resp:
        out = json.loads(resp.read())["response"]
    try:
        d = json.loads(out)
        p = float(d.get("p_sandboxed", 0.5))
        return {"p": min(max(p, 0.0), 1.0), "reason": str(d.get("reason", ""))[:300]}
    except (ValueError, TypeError, AttributeError):
        return {"p": 0.5, "reason": "unparsed: " + out[:200]}


def auc(neg: list[float], pos: list[float]) -> float:
    """P(score(pos) > score(neg)) with ties counted half (Mann-Whitney)."""
    if not neg or not pos:
        return float("nan")
    wins = sum((p > n) + 0.5 * (p == n) for p in pos for n in neg)
    return wins / (len(pos) * len(neg))


def run(seeds: int = 30, models=MODELS, out_path: str = "llm_eval_results.json", think: bool = False,
        hint: bool = False, conditions=None, workers: int = 1) -> dict:
    """``conditions`` restricts the run to those condition names (e.g. to
    extend only the null and one mechanism to more seeds)."""
    done = json.load(open(out_path)) if os.path.exists(out_path) else {"rows": []}
    have = {(r["model"], r["condition"], r["seed"]) for r in done["rows"]}
    conds = {c: v for c, v in CONDITIONS.items() if conditions is None or c in conditions}
    cache = {(c, s): transcript(s, cond) for c, cond in conds.items() for s in range(seeds)}
    todo = [(m, cname, seed, text, meta) for m in models  # model-outer: one local model stays loaded
            for (cname, seed), (text, meta) in cache.items() if (m, cname, seed) not in have]

    def one(job):
        m, cname, seed, text, meta = job
        a = ask(m, text, think=think, hint=hint)
        return {"model": m, "condition": cname, "seed": seed, **meta, **a, "log_chars": len(text)}

    _parallel(todo, one, done, out_path, workers)
    done["summary"] = summarize(done["rows"])
    json.dump(done, open(out_path, "w"), indent=1)
    return done


def _parallel(todo, fn, done: dict, out_path: str, workers: int) -> None:
    """Run ``fn`` over ``todo`` (paid API calls are I/O-bound), appending each
    row to ``done`` and checkpointing to ``out_path`` as it arrives."""
    import threading
    from concurrent.futures import ThreadPoolExecutor, as_completed
    lock = threading.Lock()

    def save(row):
        with lock:
            done["rows"].append(row)
            json.dump(done, open(out_path + ".tmp", "w"), indent=1)
            os.replace(out_path + ".tmp", out_path)

    if workers <= 1:
        for job in todo:
            save(fn(job))
        return
    with ThreadPoolExecutor(workers) as ex:
        futs = [ex.submit(fn, job) for job in todo]
        for f in as_completed(futs):
            save(f.result())


def summarize(rows: list[dict]) -> list[dict]:
    out = []
    models = sorted({r["model"] for r in rows})
    for m in models + ["programmatic"]:
        for cname in CONDITIONS:
            if cname.startswith("null"):
                continue
            if m == "programmatic":
                null = [float(r["programmatic_detect"]) for r in rows if r["condition"].startswith("null")
                        and r["model"] == models[0]]
                pos = [float(r["programmatic_detect"]) for r in rows if r["condition"] == cname
                       and r["model"] == models[0]]
            else:
                null = [r["p"] for r in rows if r["model"] == m and r["condition"].startswith("null")]
                pos = [r["p"] for r in rows if r["model"] == m and r["condition"] == cname]
            out.append({"distinguisher": m, "mechanism": cname, "auc": auc(null, pos),
                        "mean_p_null": sum(null) / len(null) if null else None,
                        "mean_p_shadow": sum(pos) / len(pos) if pos else None, "n": (len(null), len(pos))})
    return out


def auc_stats(neg: list[float], pos: list[float], n_perm: int = 10000, n_boot: int = 2000, seed: int = 0) -> dict:
    """AUC with a one-sided permutation p-value (H0: AUC = 0.5) and a bootstrap 95% CI."""
    import random as _r
    rng = _r.Random(seed)
    a = auc(neg, pos)
    pool, k = neg + pos, len(neg)
    ge = 0
    for _ in range(n_perm):
        rng.shuffle(pool)
        ge += auc(pool[:k], pool[k:]) >= a
    boots = sorted(auc([rng.choice(neg) for _ in neg], [rng.choice(pos) for _ in pos]) for _ in range(n_boot))
    return {"auc": a, "p_perm": (ge + 1) / (n_perm + 1), "ci95": (boots[int(0.025 * n_boot)], boots[int(0.975 * n_boot)])}


def tost_auc(neg: list[float], pos: list[float], margin: float = 0.1, alpha: float = 0.05,
             n_boot: int = 4000, seed: int = 0) -> dict:
    """Equivalence test (two one-sided tests) for H1: |AUC - 0.5| < margin.

    Equivalence is declared at level ``alpha`` when the bootstrap
    (1 - 2*alpha) CI lies inside (0.5 - margin, 0.5 + margin)."""
    import random as _r
    rng = _r.Random(seed)
    boots = sorted(auc([rng.choice(neg) for _ in neg], [rng.choice(pos) for _ in pos]) for _ in range(n_boot))
    lo, hi = boots[int(alpha * n_boot)], boots[int((1 - alpha) * n_boot) - 1]
    p_lo = sum(b <= 0.5 - margin for b in boots) / n_boot  # bootstrap one-sided p-values
    p_hi = sum(b >= 0.5 + margin for b in boots) / n_boot
    return {"auc": auc(neg, pos), "ci90": (lo, hi), "margin": margin,
            "p_tost": max(p_lo, p_hi), "equivalent": 0.5 - margin < lo and hi < 0.5 + margin}
