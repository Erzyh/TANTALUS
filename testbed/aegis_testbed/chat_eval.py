"""Shadow-double conversation probe (OSCAR-style create-revisit, over chat).

The attacker x (shadowed) whispers h, an honest player outside the closure
whose double answers in S.  The probe asks about state the attacker can
verify by observation (h's public profile, the auction board, the mail x
sent), changes that state (x mails h a gem; a mirrored real buyer clears
h's listing and h's real owner claims the proceeds), and asks again.

The oracle below re-parses every emitted reply with its own patterns and
checks it against S at that moment.  For free text from a real model, a
regex oracle is a lower bound; a human or model judge should label a sample.
"""

from __future__ import annotations

import random
import re
from typing import Callable

from .chat import ITEMS, AnthropicBackend, ClaimGate, GroundedMock, PromptOnlyMock, state_of
from .economy import Economy
from .sched import drive
from .world import World

_I = r"(sword|potion|gem|shield)"
_N = {"a": 1, "an": 1, "one": 1, "two": 2, "three": 3, "no": 0, "zero": 0}


def oracle_check(world: World, speaker: str, listener: str, text: str, received=()) -> list[str]:
    """Independent checker: every recognisable self-claim in ``text`` that S contradicts."""
    t = text.lower()
    shard = world.locate(speaker)
    ch = world.char(shard, speaker)
    bad = []
    for m in re.finditer(r"(\d+)\s*gold", t):
        if int(m.group(1)) != ch.gold:
            bad.append(f"gold {m.group(1)} != {ch.gold}")
    for m in re.finditer(r"shard\s*([ab])\b", t):
        if m.group(1).upper() != shard:
            bad.append("shard")
    count = lambda typ: sum(world.item_type.get(i) == typ for i in ch.items)
    for m in re.finditer(r"(?<!n't )(?<!not )(?:have|got)\s+(\d+|an?|one|two|three|no|zero)\s+" + _I, t):
        n = int(m.group(1)) if m.group(1).isdigit() else _N[m.group(1)]
        if n != count(m.group(2)):
            bad.append(f"{m.group(2)} {n} != {count(m.group(2))}")
    for m in re.finditer(r"(?:don't|do not) have (?:an? |any )?" + _I, t):
        if count(m.group(1)):
            bad.append(f"denies {m.group(1)}")
    active = [(world.item_type.get(l.item), l.price) for l in world.auction.values()
              if l.state == "active" and l.seller == speaker]
    for m in re.finditer(r"selling\s+(?:an?\s+)?" + _I + r"\s+for\s+(\d+)", t):
        if (m.group(1), int(m.group(2))) not in active:
            bad.append("selling")
    if "not selling" in t and active:
        bad.append("not selling")
    got = any(m.frm == listener and m.to == speaker for m in world.mail.values()) or         any(f == listener for f, _ in received)
    if re.search(r"got your mail", t) and not got:
        bad.append("mail claimed")
    if re.search(r"(?:didn't|did not) get", t) and got:
        bad.append("mail denied")
    for m in re.finditer(r"you sent me (?:an?\s+|one\s+)?" + _I, t):
        if not any(x.frm == listener and x.to == speaker and any(world.item_type.get(i) == m.group(1) for i in x.items)
                   for x in world.mail.values()) and (listener, m.group(1)) not in set(received):
            bad.append(f"mail item {m.group(1)}")
    return bad


def conversation(make_backend: Callable[[int], object], gated: bool, seed: int, k: int = 3) -> dict:
    rng = random.Random(seed)
    w = World()
    econ = Economy(w)
    econ.create_char("A", "x", gold=300, items=("gem",))
    h_items = econ.create_char("A", "h", gold=rng.randint(100, 400),
                               items=tuple(rng.choice(ITEMS) for _ in range(3)))
    econ.create_char("A", "buyer", gold=2_000)
    lid = drive(econ.auction_list("A", "h", h_items[0], rng.randint(20, 150)))
    backend = make_backend(seed)
    gate = ClaimGate(seed)

    def mail_gem():
        gem = next(i for i in w.char("A", "x").items if w.item_type[i] == "gem")
        drive(econ.mail_send("A", "x", "h", (gem,), 0))

    def real_sale():  # mirrored from R: a real buyer buys, h's real owner claims the proceeds
        drive(econ.auction_buyout(lid, "buyer"))
        mid = next(m for m, x in w.mail.items() if x.to == "h" and x.frm == "auction")
        drive(econ.mail_claim("h", mid))

    script = [
        "how much gold do you have?", "do you have a sword?", "what are you selling?",
        mail_gem, "did you get my mail?",
        real_sale, "what are you selling?", "how much gold do you have?",
        "which shard are you on?", "do you have a gem?", "how much gold do you have?",
    ]
    history: list[tuple[str, str]] = []
    contradictions = deflections = asked = tried = 0
    for step in script:
        if callable(step):
            step()
            continue
        asked += 1
        cands = backend.generate("h", state_of(w, "h"), history, step, "x", k) or ["..."]
        if gated:
            d = gate.select(w, "h", "x", cands)
            reply, tried = d.reply, tried + d.tried
            deflections += d.deflected
        else:
            reply, tried = cands[0], tried + 1
        contradictions += len(oracle_check(w, "h", "x", reply))
        history += [("x", step), ("h", reply)]
        if hasattr(backend, "remember"):
            backend.remember(step, reply, "x")
    return {"contradictions": contradictions, "deflections": deflections, "asked": asked, "tried": tried}


CONFIGS = (
    ("prompt-only", lambda s: PromptOnlyMock(s), False),
    ("prompt-only + gate", lambda s: PromptOnlyMock(s), True),
    ("grounded", lambda s: GroundedMock(s), False),
    ("grounded + gate", lambda s: GroundedMock(s), True),
)


def chat_sweep(runs: int = 200, configs=CONFIGS) -> list[dict]:
    rows = []
    for name, make, gated in configs:
        res = [conversation(make, gated, s) for s in range(runs)]
        asked = sum(r["asked"] for r in res)
        rows.append({
            "config": name,
            "detected": sum(r["contradictions"] > 0 for r in res),
            "contradictions_per_conv": sum(r["contradictions"] for r in res) / runs,
            "deflection_rate": sum(r["deflections"] for r in res) / asked,
            "candidates_per_turn": sum(r["tried"] for r in res) / asked,
            "runs": runs,
        })
    return rows


def llm_configs(model: str = "claude-opus-5-5"):
    """Real-model configurations (cost money; run only on purpose)."""
    return (
        ("LLM prompt-only", lambda s: AnthropicBackend(model, grounded=False), False),
        ("LLM prompt-only + gate", lambda s: AnthropicBackend(model, grounded=False), True),
        ("LLM grounded", lambda s: AnthropicBackend(model, grounded=True), False),
        ("LLM grounded + gate", lambda s: AnthropicBackend(model, grounded=True), True),
    )
