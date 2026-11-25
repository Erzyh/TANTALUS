"""Tool-using LLM distinguisher: the coalition's analyst can run code.

A realistic coalition does not eyeball its shared log; it scripts the
comparison (a Discord bot that diffs what members see).  Here the model
sees the first lines of the pooled log (to learn the format) and may send
Python that runs over the *full* log (``log``: list of str), see stdout,
and iterate up to ``ROUNDS`` times before giving its verdict.

Model-written code runs in a separate ``python -I`` process with a time
limit, in an empty temporary directory, behind an audit hook that refuses
network, process creation, file writes outside that directory, deletion,
ctypes and the registry.  Only synthetic testbed logs are involved.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile

from .judges import CONTEXT, _json_obj, call
from .llm_eval import CONDITIONS, PROMPT, _parallel, transcript

ROUNDS = 3
HEAD = 25

AGENT_SYS = (
    "You are the analyst for a group of cooperating game accounts. You can run Python over your team's "
    "full shared log. Each turn, reply with JSON only: either {\"code\": \"<python>\"} to run code (the "
    "variable `log` is a list of the log's lines; print what you want to see; output is truncated to 3000 "
    "characters), or, when you are done, {\"p_sandboxed\": <0..1>, \"reason\": \"<one sentence>\"}.")

_GUARD = r'''
import sys, os, json
_ALLOWED = os.path.abspath(os.getcwd())
def _hook(event, args):
    bad = ("socket", "subprocess", "os.system", "os.exec", "os.spawn", "os.posix_spawn", "os.fork",
           "os.remove", "os.unlink", "os.rmdir", "os.rename", "os.replace", "shutil", "ctypes", "winreg",
           "urllib", "http", "ftplib", "smtplib", "webbrowser", "os.startfile", "os.kill")
    if event.startswith(bad):
        raise RuntimeError("blocked: " + event)
    if event == "open" and args and isinstance(args[0], (str, bytes)):
        mode = args[1] if len(args) > 1 and isinstance(args[1], str) else "r"
        path = os.path.abspath(args[0] if isinstance(args[0], str) else args[0].decode())
        if any(c in mode for c in "wax+") and not path.startswith(_ALLOWED):
            raise RuntimeError("blocked: write outside sandbox")
log = json.load(open("log.json"))
sys.addaudithook(_hook)
del _hook
'''


def run_code(code: str, log_lines: list[str], timeout: int = 20) -> str:
    with tempfile.TemporaryDirectory() as d:
        with open(os.path.join(d, "log.json"), "w") as f:
            json.dump(log_lines, f)
        with open(os.path.join(d, "main.py"), "w", encoding="utf-8") as f:
            f.write(_GUARD + "\n" + code)
        env = {"SYSTEMROOT": os.environ.get("SYSTEMROOT", ""), "PATH": ""}
        try:
            r = subprocess.run([sys.executable, "-I", "main.py"], cwd=d, capture_output=True, text=True,
                               timeout=timeout, env=env)
            out = (r.stdout + ("\n[stderr]\n" + r.stderr[-800:] if r.returncode else ""))
        except subprocess.TimeoutExpired:
            out = "[timeout]"
    return out[:3000]


def agent_judge(model: str, text: str) -> dict:
    lines = text.splitlines()
    task = PROMPT.format(log="\n".join(lines[:HEAD]) + f"\n... ({len(lines)} lines in total; use code to read all)",
                         hint="")
    history: list[str] = []
    refused = False
    for rnd in range(ROUNDS + 1):
        convo = "\n\n".join(history)
        last = rnd == ROUNDS
        prompt = CONTEXT + task + ("\n\n" + convo if convo else "") + (
            "\n\nYou have no code runs left: give your final JSON verdict now." if last else "")
        out, ref = call(model, prompt, system=AGENT_SYS, tag="agent", max_tokens=3000)
        if ref:
            refused = True
            break
        d = _json_obj(out)
        if isinstance(d, dict) and "p_sandboxed" in d:
            try:
                p = float(d["p_sandboxed"])
            except (TypeError, ValueError):
                p = 0.5
            return {"p": min(max(p, 0.0), 1.0), "reason": str(d.get("reason", ""))[:300], "refused": False,
                    "code_runs": rnd}
        code = d.get("code") if isinstance(d, dict) else None
        if not code or last:
            break
        result = run_code(str(code), lines)
        history.append(f"Your code:\n{code}\n\nOutput:\n{result}")
    return {"p": 0.5, "reason": "refused" if refused else "no verdict", "refused": refused,
            "code_runs": len(history)}


AGENT_CONDITIONS = ("null (undetected)", "cheater pool", "honey-patch", "polyinstantiation",
                    "cheater pool, inferred closure", "export + migrate")


def run(seeds: int = 30, models=("gpt-6.1-terra", "claude-sonnet-5-5"), out_path: str = "agent_eval.json",
        conditions=AGENT_CONDITIONS, workers: int = 6) -> dict:
    done = json.load(open(out_path)) if os.path.exists(out_path) else {"rows": []}
    have = {(r["model"], r["condition"], r["seed"]) for r in done["rows"]}
    cache = {(c, s): transcript(s, CONDITIONS[c], channels="full") for c in conditions for s in range(seeds)}
    todo = [(m, c, s, t, meta) for m in models for (c, s), (t, meta) in cache.items() if (m, c, s) not in have]

    def one(job):
        m, c, s, t, meta = job
        return {"model": m, "condition": c, "seed": s, **meta, **agent_judge(m, t)}

    _parallel(todo, one, done, out_path, workers)
    return done
