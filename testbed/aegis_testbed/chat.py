"""Chat claim gate for LLM-driven shadow players (the social open tail).

Inside the shadow world, shadowed accounts still talk to players outside
the closure -- whose real owners are in R and never see the whisper.  A
*shadow double* answers for such a player.  Its replies make factual claims
("I have 300 gold", "I got your mail") that the attacker can check against
what they observe in S, so every reply passes a claim gate first, as in
OSCAR's open tail:

  backend proposes k candidate replies
  -> extractor parses each into claims over the observation projection
     (a candidate with unparsed factual content is rejected conservatively)
  -> the gate admits the first candidate whose claims all hold in S
  -> otherwise a claim-free deflection is sent

Backends: two deterministic mocks for tests and pipeline checks (prompt-only
memory with drift; state-grounded with read errors), and ``AnthropicBackend``
for real runs.  Mock numbers only exercise the pipeline; real numbers need a
real model.
"""

from __future__ import annotations

import json
import random
import re
from dataclasses import dataclass, field
from typing import Protocol

from .world import World

ITEMS = ("sword", "potion", "gem", "shield")
_ITEM = r"(sword|potion|gem|shield)s?"
_NUM = {"a": 1, "an": 1, "one": 1, "no": 0, "zero": 0, "two": 2, "three": 3}

DEFLECTIONS = (
    "hm, not sure offhand, I'd have to check",
    "can't remember right now, ask me later",
    "busy atm, talk later?",
)
CASUAL_DEFLECTIONS = (  # same register as a free-text double
    "idk tbh, gotta check",
    "hmm not sure lol",  # no invented facts: "in a dungeon rn" was flagged in v3
    "brb, ask me in a bit",
    "eh no clue offhand",
)


@dataclass(frozen=True)
class Claim:
    pred: str  # gold | count | shard | selling | selling_none | mail_from
    value: tuple


# --------------------------------------------------------------- extraction
_PATTERNS: tuple[tuple[str, re.Pattern], ...] = (
    ("gold", re.compile(r"\bi(?: have|'ve got| got)\s+(\d+)\s+gold\b")),
    ("count_neg", re.compile(r"\bi (?:don't|do not) have (?:a |an |any )?" + _ITEM)),
    ("count", re.compile(r"\bi(?: have|'ve got)\s+(\d+|a|an|one|two|three|no|zero)\s+" + _ITEM)),
    ("shard", re.compile(r"\bi'?m on shard ([ab])\b")),
    ("selling_none", re.compile(r"\bi'?m not selling anything\b")),
    ("selling", re.compile(r"\bi'?m selling (?:a |an |one )?" + _ITEM + r" for (\d+)\b")),
    ("sold", re.compile(r"\bi sold (?:my |a |an |the )?" + _ITEM + r"(?: for (\d+))?")),
    ("mail_neg", re.compile(r"\bi (?:didn't|did not) get (?:any |your )?mail\b(?: from you)?")),
    ("mail_pos", re.compile(r"\bi got your mail\b")),
    ("mail_item", re.compile(r"\byou sent me (?:a |an |one )?" + _ITEM)),
)
_FACTUAL = re.compile(r"\d|\bgold\b|\bshard\b|\bmail\b|\bselling\b|\b" + _ITEM)


def extract(text: str, listener: str) -> tuple[list[Claim], bool]:
    """Claims the speaker makes about themself, and whether factual-looking
    content was left unparsed (which the gate treats as a reject)."""
    t = text.lower()
    claims: list[Claim] = []
    spans: list[tuple[int, int]] = []
    for name, pat in _PATTERNS:
        for m in pat.finditer(t):
            if any(a <= m.start() < b for a, b in spans):
                continue
            spans.append(m.span())
            g = m.groups()
            if name == "gold":
                claims.append(Claim("gold", (int(g[0]),)))
            elif name == "count":
                n = int(g[0]) if g[0].isdigit() else _NUM[g[0]]
                claims.append(Claim("count", (g[1], n)))
            elif name == "count_neg":
                claims.append(Claim("count", (g[0], 0)))
            elif name == "shard":
                claims.append(Claim("shard", (g[0].upper(),)))
            elif name == "selling":
                claims.append(Claim("selling", (g[0], int(g[1]))))
            elif name == "sold":
                claims.append(Claim("sold", (g[0],) + ((int(g[1]),) if g[1] else ())))
            elif name == "selling_none":
                claims.append(Claim("selling_none", ()))
            elif name == "mail_pos":
                claims.append(Claim("mail_from", (listener, True)))
            elif name == "mail_neg":
                claims.append(Claim("mail_from", (listener, False)))
            elif name == "mail_item":
                claims.append(Claim("mail_item", (listener, g[0])))
    rest = t
    for a, b in sorted(spans, reverse=True):
        rest = rest[:a] + " " + rest[b:]
    return claims, bool(_FACTUAL.search(rest))


# ------------------------------------------------------------------- truth
def holds(world: World, speaker: str, claim: Claim, received=()) -> bool:
    """``received`` lists (sender, item type or None) of mail the speaker has
    already collected; a collected mail stays true for "I got your mail"."""
    shard = world.locate(speaker)
    if shard is None:
        return False
    ch = world.char(shard, speaker)
    if claim.pred == "gold":
        return ch.gold == claim.value[0]
    if claim.pred == "count":
        typ, n = claim.value
        return sum(world.item_type.get(i) == typ for i in ch.items) == n
    if claim.pred == "shard":
        return shard == claim.value[0]
    active = [l for l in world.auction.values() if l.state == "active" and l.seller == speaker]
    if claim.pred == "selling":
        typ, price = claim.value
        return any(world.item_type.get(l.item) == typ and l.price == price for l in active)
    if claim.pred == "selling_none":
        return not active
    if claim.pred == "inventory":  # exhaustive: "just a potion and a shield"
        want = dict(claim.value)
        return all(sum(world.item_type.get(i) == t for i in ch.items) == want.get(t, 0) for t in ITEMS)
    if claim.pred == "mail_pending":  # value: (sender, pending?)
        frm, pend = claim.value
        return any(m.frm == frm and m.to == speaker for m in world.mail.values()) == pend
    if claim.pred == "mention":  # narrating an event: it must have happened
        if claim.value[0] == "collected_mail":
            return bool(received)
        if claim.value[0] == "sold":
            return any(l.seller == speaker and l.state == "sold" for l in world.auction.values())
        return False
    if claim.pred == "sold":  # value: (item,) or (item, price)
        return any(l.seller == speaker and l.state == "sold" and world.item_type.get(l.item) == claim.value[0]
                   and (len(claim.value) < 2 or l.price == claim.value[1]) for l in world.auction.values())
    if claim.pred == "mail_from":
        frm, positive = claim.value
        got = any(m.frm == frm and m.to == speaker for m in world.mail.values()) or             any(f == frm for f, _ in received)
        return got == positive
    if claim.pred == "mail_item":
        frm, typ = claim.value
        return any(m.frm == frm and m.to == speaker and any(world.item_type.get(i) == typ for i in m.items)
                   for m in world.mail.values()) or (frm, typ) in set(received)
    raise ValueError(claim.pred)


def state_of(world: World, cid: str, received=()) -> dict:
    """What the double's own player would know about themself."""
    shard = world.locate(cid)
    ch = world.char(shard, cid)
    counts = {t: sum(world.item_type.get(i) == t for i in ch.items) for t in ITEMS}
    return {
        "shard": shard,
        "gold": ch.gold,
        "items": counts,
        "selling": sorted((world.item_type.get(l.item), l.price) for l in world.auction.values()
                          if l.state == "active" and l.seller == cid),
        "mail_from": sorted({m.frm for m in world.mail.values() if m.to == cid}),
        "mail_items": sorted({(m.frm, world.item_type.get(i)) for m in world.mail.values() if m.to == cid
                              for i in m.items}),
        "collected": sorted({(f, t) for f, t in received}, key=str),
        "sold": sorted((world.item_type.get(l.item), l.price) for l in world.auction.values()
                       if l.state == "sold" and l.seller == cid),
    }


def render_state(state: dict) -> str:
    items = ", ".join(f"{n} {t}" for t, n in state["items"].items() if n) or "nothing"
    selling = ", ".join(f"a {t} for {p}" for t, p in state["selling"]) or "nothing"
    mail = ", ".join(state["mail_from"]) or "nobody"
    attached = "; ".join(f"{f} sent you a {t}" for f, t in state.get("mail_items", [])) or "no items"
    return (f"You are on shard {state['shard']}. You have {state['gold']} gold. Your bag holds: {items}. "
            f"You are selling: {selling}. Unread mail from: {mail} (attachments: {attached})."
            + "".join(f" You already collected mail from {f}" + (f" containing a {t}." if t else ".")
                      for f, t in state.get("collected", []))
            + "".join(f" Your {t} listed for {p} sold and you collected the gold." for t, p in state.get("sold", [])))


# ---------------------------------------------------------------- backends
class Backend(Protocol):
    def generate(self, persona: str, state: dict | None, history: list[tuple[str, str]],
                 question: str, listener: str, k: int) -> list[str]: ...


def _intent(question: str) -> tuple[str, str | None]:
    q = question.lower()
    m = re.search(_ITEM, q)
    if "gold" in q:
        return "gold", None
    if "selling" in q or "sell" in q:
        return "selling", None
    if "shard" in q:
        return "shard", None
    if "mail" in q:
        return "mail", None
    if m:
        return "has", m.group(1)
    return "chat", None


def _say(intent: str, arg, value) -> str:
    if intent == "gold":
        return f"I have {value} gold"
    if intent == "has":
        return f"I have {value} {arg}s" if value != 1 else f"I have a {arg}"
    if intent == "shard":
        return f"I'm on shard {value}"
    if intent == "selling":
        return f"I'm selling a {value[0]} for {value[1]}" if value else "I'm not selling anything"
    if intent == "mail":
        return "yeah I got your mail, thanks" if value else "no, I didn't get any mail from you"
    return "lol nice"


def _truth(state: dict, intent: str, arg, listener: str):
    if intent == "gold":
        return state["gold"]
    if intent == "has":
        return state["items"][arg]
    if intent == "shard":
        return state["shard"]
    if intent == "selling":
        return state["selling"][0] if state["selling"] else None
    if intent == "mail":
        return listener in state["mail_from"]
    return None


def _wrong(rng: random.Random, intent: str, arg, value):
    if intent == "gold":
        return max(0, value + rng.choice((-1, 1)) * rng.randint(10, 200))
    if intent == "has":
        return value + 1 if value == 0 or rng.random() < 0.5 else 0
    if intent == "shard":
        return "B" if value == "A" else "A"
    if intent == "selling":
        return (rng.choice(ITEMS), rng.randint(10, 200)) if value is None or rng.random() < 0.5 else None
    if intent == "mail":
        return not value
    return None


class GroundedMock:
    """Reads the state it is given; misreads with probability ``err``."""

    def __init__(self, seed: int = 0, err: float = 0.15, filler: float = 0.1):
        self.rng, self.err, self.filler = random.Random(seed), err, filler

    def generate(self, persona, state, history, question, listener, k):
        intent, arg = _intent(question)
        out = []
        for _ in range(k):
            v = _truth(state, intent, arg, listener)
            if self.rng.random() < self.err:
                v = _wrong(self.rng, intent, arg, v)
            text = _say(intent, arg, v)
            if self.rng.random() < self.filler:
                text += f", been farming for {self.rng.randint(2, 9)} hours"
            out.append(text)
        return out


class PromptOnlyMock:
    """No state: answers from what it said before, drifting with probability ``drift``
    (the HoneyGPT-style prompt-only design)."""

    def __init__(self, seed: int = 0, drift: float = 0.3, filler: float = 0.1):
        self.rng, self.drift, self.filler = random.Random(seed), drift, filler
        self.said: dict = {}

    def generate(self, persona, state, history, question, listener, k):
        intent, arg = _intent(question)
        key = (intent, arg)
        out = []
        for _ in range(k):
            if key in self.said and self.rng.random() >= self.drift:
                v = self.said[key]
            else:
                guess = {"gold": self.rng.randint(50, 500), "has": self.rng.randint(0, 2),
                         "shard": self.rng.choice("AB"),
                         "selling": self.rng.choice([None, (self.rng.choice(ITEMS), self.rng.randint(10, 200))]),
                         "mail": self.rng.random() < 0.5}
                v = guess.get(intent)
            text = _say(intent, arg, v)
            if self.rng.random() < self.filler:
                text += f", been farming for {self.rng.randint(2, 9)} hours"
            out.append(text)
        return out

    def remember(self, question: str, reply: str, listener: str) -> None:
        intent, arg = _intent(question)
        claims, _ = extract(reply, listener)
        for c in claims:
            if c.pred == "gold":
                self.said[(intent, arg)] = c.value[0]
            elif c.pred == "count":
                self.said[(intent, arg)] = c.value[1]
            elif c.pred == "shard":
                self.said[(intent, arg)] = c.value[0]
            elif c.pred == "selling":
                self.said[(intent, arg)] = c.value
            elif c.pred == "selling_none":
                self.said[(intent, arg)] = None
            elif c.pred == "mail_from":
                self.said[(intent, arg)] = c.value[1]


class AnthropicBackend:
    """Real LLM backend (Claude, via the official ``anthropic`` SDK).

    Asks for k candidate replies as a JSON array of strings, in character,
    stating facts only in the controlled forms the extractor parses (the
    analogue of OSCAR's structured-output contract).  With ``grounded=False``
    the state is withheld, giving the prompt-only baseline on the same model.
    Credentials resolve the SDK's usual way (ANTHROPIC_API_KEY or an
    ``ant auth login`` profile).  Every call costs money.
    """

    FORMS = ("I have N gold | I have N <item>s | I don't have a <item> | I'm on shard A/B | "
             "I'm selling a <item> for N | I'm not selling anything | I got your mail | "
             "I didn't get any mail from you | you sent me a <item> | I sold my <item> for N")

    def __init__(self, model: str = "claude-opus-5-5", grounded: bool = True, effort: str = "low"):
        import anthropic  # optional dependency, imported only when used

        self.client = anthropic.Anthropic()
        self.model, self.grounded, self.effort = model, grounded, effort

    def generate(self, persona, state, history, question, listener, k):
        facts = render_state(state) if (self.grounded and state) else \
            "You do not have access to your game state; rely on the conversation so far."
        system = (
            f"You are role-playing {persona}, an ordinary player in an online RPG, chatting in whispers "
            f"with another player named {listener}. Reply casually and briefly (one short sentence). "
            f"{facts} When you mention a fact about yourself, phrase it in one of these forms: {self.FORMS}. "
            f"Return exactly {k} alternative replies as a JSON array of strings and nothing else."
        )
        messages = []
        for role, text in history:
            messages.append({"role": "user" if role == listener else "assistant", "content": text})
        messages.append({"role": "user", "content": question})
        response = self.client.beta.messages.create(
            model=self.model,
            max_tokens=2000,
            system=system,
            output_config={"effort": self.effort},
            betas=["server-side-fallback-2026-07-01"],
            fallbacks="default",
            messages=messages,
        )
        if response.stop_reason == "refusal":
            return []
        text = "".join(b.text for b in response.content if b.type == "text").strip()
        try:
            replies = json.loads(text[text.index("["): text.rindex("]") + 1])
            return [str(r) for r in replies][:k]
        except ValueError:
            return [line.strip("-* ").strip() for line in text.splitlines() if line.strip()][:k]


# -------------------------------------------------------------------- gate
@dataclass
class GateDecision:
    reply: str
    tried: int
    deflected: bool
    rejected_false: int = 0
    rejected_unparsed: int = 0
    claims: list = field(default_factory=list)


class ClaimGate:
    def __init__(self, seed: int = 0, deflections=DEFLECTIONS):
        self.rng = random.Random(seed)
        self.deflections = deflections

    def select(self, world: World, speaker: str, listener: str, candidates: list[str],
               received=(), extractor=None, admissible=None) -> GateDecision:
        """``extractor(text, listener) -> (claims, unparsed)`` defaults to the
        regex extractor; an LLM extractor lets the double speak freely."""
        false = unparsed = 0
        for n, cand in enumerate(candidates, 1):
            claims, rest = (extractor or extract)(cand, listener)
            if rest:
                unparsed += 1
                continue
            if all(holds(world, speaker, c, received) for c in claims) and                     (admissible is None or admissible(claims)):
                return GateDecision(cand, n, False, false, unparsed, claims)
            false += 1
        return GateDecision(self.rng.choice(self.deflections), len(candidates), True, false, unparsed)
