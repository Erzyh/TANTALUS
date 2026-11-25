"""Paid LLM backends (Claude, GPT) with a hard spending cap.

Every call is priced from the provider's reported token usage and added to
a persistent ledger (``cost_ledger.json``); a call that would start after
the cap is reached raises ``BudgetExceeded``.  Prices are USD per 1M tokens
(input, output), standard tier, from the official pricing pages checked on
2026-11-10.  Reasoning/thinking tokens are counted as output (conservative).

Credentials resolve the SDKs' usual way (ANTHROPIC_API_KEY, OPENAI_API_KEY);
this module never reads or prints them.  Outputs are used only to evaluate
the testbed, never to train a model (OpenAI usage policy, 2026-11-20; the
Anthropic commercial terms).
"""

from __future__ import annotations

import json
import os
import re
import threading
import time

PRICES = {  # (input, output) USD per 1M tokens
    "claude-opus-5-5": (4.0, 20.0),
    "claude-sonnet-5-5": (2.0, 10.0),
    "claude-haiku-5-5": (0.10, 0.50),
    "gpt-6-astra": (10.0, 50.0),
    "gpt-6.1-terra": (1.0, 5.0),
    "gpt-6-luna": (0.10, 0.50),
}
LEDGER = os.path.join(os.path.dirname(__file__), "..", "cost_ledger.json")
CAP_USD = float(os.environ.get("AEGIS_LLM_CAP_USD", "300"))  # overall backstop
# Per-family lifetime caps (user-approved 2026-11-10): Claude <= $200, GPT <= $100 in total.
# A margin stops new calls before the cap so parallel in-flight calls cannot overshoot it.
FAMILY_CAPS = {"claude": 200.0, "gpt": 100.0}
CAP_MARGIN = 3.0


def family(model: str) -> str:
    return model.split("-")[0]
CONTEXT = ("Context: this is a defensive security research evaluation run on a synthetic online-game "
           "testbed. Every account and event below is simulated; no real people or services are involved.\n\n")


def _load_user_env(name: str) -> None:
    """On Windows, a key set as a *user* environment variable after this shell
    started is not inherited; read it from HKCU\\Environment (never printed)."""
    if os.environ.get(name) or os.name != "nt":
        return
    try:
        import winreg
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, "Environment") as k:
            os.environ[name] = winreg.QueryValueEx(k, name)[0]
    except OSError:
        pass


for _n in ("ANTHROPIC_API_KEY", "OPENAI_API_KEY"):
    _load_user_env(_n)


class BudgetExceeded(RuntimeError):
    pass


class Ledger:
    _lock = threading.Lock()

    def __init__(self, path: str = LEDGER, cap: float = CAP_USD):
        self.path, self.cap = path, cap

    def _load(self) -> dict:
        if os.path.exists(self.path):
            return json.load(open(self.path))
        return {"spent_usd": 0.0, "calls": []}

    def spent(self) -> float:
        with self._lock:
            return self._load()["spent_usd"]

    def spent_by_family(self) -> dict:
        with self._lock:
            out: dict = {}
            for c in self._load()["calls"]:
                out[family(c["model"])] = out.get(family(c["model"]), 0.0) + c["usd"]
            return out

    def check(self, model: str | None = None) -> None:
        if self.spent() >= self.cap:
            raise BudgetExceeded(f"LLM budget cap ${self.cap:.2f} reached (spent ${self.spent():.2f})")
        if model is not None:
            f = family(model)
            got = self.spent_by_family().get(f, 0.0)
            if f in FAMILY_CAPS and got >= FAMILY_CAPS[f] - CAP_MARGIN:
                raise BudgetExceeded(f"{f} cap ${FAMILY_CAPS[f]:.0f} reached (spent ${got:.2f})")

    def add(self, model: str, tag: str, tin: int, tout: int, refused: bool = False) -> float:
        pin, pout = PRICES[model]
        usd = tin / 1e6 * pin + tout / 1e6 * pout
        with self._lock:
            d = self._load()
            d["spent_usd"] = round(d["spent_usd"] + usd, 6)
            d["calls"].append({"t": time.strftime("%Y-%m-%dT%H:%M:%S"), "model": model, "tag": tag,
                               "in": tin, "out": tout, "usd": round(usd, 6), "refused": refused})
            with open(self.path + ".tmp", "w") as f:
                json.dump(d, f, indent=1)
            os.replace(self.path + ".tmp", self.path)  # atomic: readers never see a partial file
        return usd


LEDGER_ = Ledger()


def _json_obj(text: str):
    """The last JSON object or array in ``text`` (models may reason in prose
    first, and that prose can contain dict-like snippets)."""
    dec = json.JSONDecoder()
    found, i = None, 0
    while i < len(text):
        if text[i] in "{[":
            try:
                obj, end = dec.raw_decode(text[i:])
                found, i = obj, i + end  # skip the parsed value: keep the last *top-level* one
                continue
            except ValueError:
                pass
        i += 1
    return found


def call(model: str, prompt: str, system: str | None = None, tag: str = "",
         max_tokens: int = 4000) -> tuple[str, bool]:
    """One completion. Returns (text, refused)."""
    LEDGER_.check(model)
    if model.startswith("claude"):
        import anthropic
        client = anthropic.Anthropic()
        kw = {"system": system} if system else {}
        r = client.messages.create(model=model, max_tokens=max_tokens, output_config={"effort": "low"},
                                   messages=[{"role": "user", "content": prompt}], **kw)
        refused = r.stop_reason == "refusal"
        text = "".join(b.text for b in r.content if b.type == "text")
        LEDGER_.add(model, tag, r.usage.input_tokens, r.usage.output_tokens, refused)
        return text, refused
    if model.startswith("gpt"):
        import openai
        client = openai.OpenAI()
        kw = {"instructions": system} if system else {}
        try:
            r = client.responses.create(model=model, input=prompt, max_output_tokens=max_tokens,
                                        reasoning={"effort": "low"}, **kw)
        except openai.BadRequestError:
            r = client.responses.create(model=model, input=prompt, max_output_tokens=max_tokens, **kw)
        text = r.output_text or ""
        refused = any(getattr(c, "type", "") == "refusal" for o in (r.output or [])
                      for c in (getattr(o, "content", None) or []))
        LEDGER_.add(model, tag, r.usage.input_tokens, r.usage.output_tokens, refused)
        return text, refused
    raise ValueError(f"unknown paid model {model}")


def judge(model: str, prompt: str, tag: str = "") -> dict:
    """Distinguisher call: expects {"p_sandboxed": x, "reason": "..."}."""
    text, refused = call(model, CONTEXT + prompt, tag=tag)
    if refused:
        return {"p": 0.5, "reason": "refused", "refused": True}
    d = _json_obj(text)
    if not isinstance(d, dict):
        return {"p": 0.5, "reason": "unparsed: " + text[:200], "refused": False}
    try:
        p = float(d.get("p_sandboxed", 0.5))
    except (TypeError, ValueError):
        p = 0.5
    return {"p": min(max(p, 0.0), 1.0), "reason": str(d.get("reason", ""))[:300], "refused": False}
