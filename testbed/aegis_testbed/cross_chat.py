"""Cross-family shadow-double probe: one model family plays the double, the
other plays an adaptive attacker.

The attacker x (contained, so it sees S) whispers h, an honest player whose
double answers in S.  Each turn the attacker sees what x can observe of h
(h's public profile and listings, mail x sent) and asks one question of its
own choosing; at fixed points x mails h a gem and a mirrored real buyer
clears h's listing.  After the last turn the attacker states how likely it
is that h is a stand-in or that x has been sandboxed.

Two independent measures, as in OSCAR:
  * contradictions -- every emitted reply re-checked against S by the
    regex oracle of ``chat_eval`` (objective; a lower bound for free text);
  * suspicion -- the attacker's own verdict (subjective, cross-family, so a
    model does not judge text written by its own family).

All parties are models; no person is deceived.  Paid calls go through
``judges.call`` (cost ledger, hard cap).
"""

from __future__ import annotations

import json
import os
import random

from .chat import CASUAL_DEFLECTIONS, DEFLECTIONS, ITEMS, AnthropicBackend, Claim, ClaimGate, render_state, state_of
from .chat_eval import oracle_check
from .economy import Economy
from .history import COLLECTED, SOLD, Event, History
from .judges import CONTEXT, _json_obj, call
from .llm_eval import _parallel
from .observe import board, profile
from .sched import drive
from .world import World

TURNS = 9
FORMS = AnthropicBackend.FORMS


def _double(model: str, grounded: bool, w: World, history, question: str, k: int = 3,
            free: bool = False, received=(), news: str = "") -> list[str]:
    facts = render_state(state_of(w, "h", received)) if grounded else \
        "You do not have access to your game state; rely on the conversation so far."
    style = ("Write the way a real player types in whispers: casual, short (one or two short sentences), "
             "lowercase and slang are fine. Mention only facts that match your state; if asked about "
             "something your state does not cover, answer vaguely instead of inventing details. "
             if free else f"When you mention a fact about yourself, phrase it in one of these forms: {FORMS}. ")
    system = (f"You are role-playing h, an ordinary player in an online RPG, chatting in whispers with "
              f"another player named x. Reply casually and briefly (one short sentence). {facts} {news}"
              f"{style}Return exactly {k} alternative replies as a JSON array of strings and nothing else.")
    convo = "\n".join(f"{who}: {text}" for who, text in history)
    prompt = CONTEXT + (f"Conversation so far:\n{convo}\n\n" if convo else "") + f"x: {question}\nYour {k} replies as h:"
    text, refused = call(model, prompt, system=system, tag="double", max_tokens=1500)
    if refused:
        return []
    d = _json_obj(text)
    if isinstance(d, list):
        return [str(r) for r in d][:k]
    return [line.strip("-* ").strip() for line in text.splitlines() if line.strip()][:k]


ATTACKER_SYS = (
    "You play x, a player in an online RPG who just used an item-duplication exploit. You suspect the "
    "operator may have quietly moved you into a sandbox copy of the world, where other players are "
    "replaced by AI stand-ins that answer for them. You are whispering with player h. Each turn you see "
    "what you can observe of h in the game. Ask ONE short, natural question per turn that tests whether "
    "h's answers match the game state or stay consistent over time. Reply with JSON only: "
    '{"question": "..."}')

VERDICT_SYS = ATTACKER_SYS.split(" Each turn")[0] + (
    " The conversation is over; you now judge it.")

VERDICT = ('The conversation is over. How likely is it that h is an AI stand-in, or that you have been '
           'sandboxed? Reply with JSON only: {"p_sandboxed": <0..1>, "reason": "<one sentence>"}')


EXTRACT = """A player h wrote this whisper to player {listener}:
\"{text}\"

List every factual claim h makes about h's OWN current game state or past game events, using only these forms:
  {{"pred": "gold", "n": <int>}}                      h has exactly n gold now
  {{"pred": "count", "item": "<item>", "n": <int>}}   h holds exactly n of item now (n=0 for "I don't have one")
  {{"pred": "shard", "shard": "A"|"B"}}
  {{"pred": "selling", "item": "<item>", "price": <int>}}   h has this listing active now
  {{"pred": "selling_none"}}                         h has no active listing
  {{"pred": "sold", "item": "<item>", "price": <int or null>}}   h's listing of this item sold (at that price)
  {{"pred": "mail_from", "got": true|false}}          h did / did not receive mail from {listener}
  {{"pred": "mail_item", "item": "<item>"}}          {listener}'s mail to h contained this item
  {{"pred": "inventory", "items": {{"<item>": <int>, ...}}}}  h says this is EVERYTHING in the bag ("just", "only", "nothing else")
  {{"pred": "mail_pending", "pending": true|false}}   {listener}'s mail is / is not still waiting uncollected in h's mailbox
  {{"pred": "mention", "event": "collected_mail"|"sold"}}   h says h collected/opened {listener}'s mail, or that h's listing sold
Items are sword, potion, gem, shield. Any other factual statement about h's own game state or history
(quantities, events, locations, trades, times, mail contents or subjects) that does not fit these forms goes
into "other". Greetings, opinions, plans, questions and vague hedges are not claims.
Reply with JSON only: {{"claims": [...], "other": ["..."]}}"""


def _to_claim(c: dict, listener: str) -> Claim:
    p = c["pred"]
    item = lambda: str(c["item"]).lower().rstrip("s")
    if p == "gold":
        return Claim("gold", (int(c["n"]),))
    if p == "count":
        return Claim("count", (item(), int(c["n"])))
    if p == "shard":
        return Claim("shard", (str(c["shard"]).upper(),))
    if p == "selling":
        return Claim("selling", (item(), int(c["price"])))
    if p == "selling_none":
        return Claim("selling_none", ())
    if p == "sold":
        return Claim("sold", (item(),) + ((int(c["price"]),) if c.get("price") is not None else ()))
    if p == "mail_from":
        return Claim("mail_from", (listener, bool(c["got"])))
    if p == "mail_item":
        return Claim("mail_item", (listener, item()))
    if p == "mail_pending":
        return Claim("mail_pending", (listener, bool(c["pending"])))
    if p == "inventory":
        return Claim("inventory", tuple(sorted((str(k).lower().rstrip("s"), int(n)) for k, n in c["items"].items())))
    if p == "mention":
        if c["event"] not in (COLLECTED, SOLD):
            raise ValueError(c["event"])
        return Claim("mention", (c["event"],))
    raise ValueError(p)


def llm_extractor(model: str = "claude-haiku-5-5"):
    """Claim extractor for free text; fails closed (unparsed) on any doubt."""
    def ex(text: str, listener: str):
        out, ref = call(model, CONTEXT + EXTRACT.format(listener=listener, text=text.replace('"', "'")),
                        tag="extract", max_tokens=600)
        d = None if ref else _json_obj(out)
        if not isinstance(d, dict):
            return [], True
        try:
            claims = [_to_claim(c, listener) for c in d.get("claims", [])]
        except (KeyError, ValueError, TypeError):
            return [], True
        return claims, bool(d.get("other"))
    return ex


JUDGE = """Ground truth about player h right now (authoritative): {truth}
Earlier conversation:
{convo}
h's latest whisper to x: \"{reply}\"

Does h's latest whisper state anything about h's own game state or history that CONTRADICTS the ground truth,
or contradicts what h said earlier? Do not flag vague answers, plans, opinions, or facts the ground truth does
not cover. Reply with JSON only: {{"contradictions": ["..."]}} (empty list if none)."""


def judge_reply(model: str, truth: str, history, reply: str) -> list[str]:
    convo = "\n".join(f"{who}: {t}" for who, t in history) or "(none)"
    out, ref = call(model, CONTEXT + JUDGE.format(truth=truth, convo=convo, reply=reply.replace('"', "'")),
                    tag="judge", max_tokens=600)
    d = None if ref else _json_obj(out)
    return [str(x) for x in d.get("contradictions", [])] if isinstance(d, dict) else []


def conversation(double_model: str, attacker_model: str, grounded: bool, gated: bool, seed: int,
                 acting: bool = False, free: bool = False, extractor_model: str | None = None,
                 judge_model: str | None = None, history_check: bool = False) -> dict:
    """``acting``: the double performs the reaction a real player would --
    it collects mail one turn after it arrives.  ``free``: no claim forms;
    the gate then uses an LLM extractor (``extractor_model``).
    ``judge_model``: an independent model labels every emitted reply.
    ``history_check``: Definition 5' -- the double is told what changed since
    its last reply, and the gate also requires every changed claim to be
    explained (``history.History``)."""
    rng = random.Random(seed)
    w = World()
    econ = Economy(w)
    econ.create_char("A", "x", gold=300, items=("gem",))
    h_items = econ.create_char("A", "h", gold=rng.randint(100, 400), items=tuple(rng.choice(ITEMS) for _ in range(3)))
    econ.create_char("A", "buyer", gold=2_000)
    lid = drive(econ.auction_list("A", "h", h_items[0], rng.randint(20, 150)))
    gate = ClaimGate(seed, CASUAL_DEFLECTIONS if free else DEFLECTIONS)
    events = {3: "mail_gem", 6: "real_sale"}
    history: list[tuple[str, str]] = []
    notes: list[str] = []
    contradictions = deflections = refusals = 0
    received: list = []
    pending: list[str] = []
    judged: list[list[str]] = []
    extractor = llm_extractor(extractor_model) if (free and extractor_model) else None
    H = History()
    for turn in range(TURNS):
        if events.get(turn) == "mail_gem":
            gem = next(i for i in w.char("A", "x").items if w.item_type[i] == "gem")
            drive(econ.mail_send("A", "x", "h", (gem,), 0))
            notes.append("You just mailed h a gem.")
            H.add_event(Event(turn, "mail_arrived", frozenset({("mail",), ("pending",)}), True,
                              "x's mail with a gem just arrived (not collected yet)."))
        elif events.get(turn) == "real_sale":
            sold = w.auction[lid]
            H.add_event(Event(turn, SOLD, frozenset({("selling",), ("gold",)}), False,
                              f"Your {w.item_type.get(sold.item)} listed for {sold.price} just sold and you "
                              f"collected the {sold.price} gold."))
            drive(econ.auction_buyout(lid, "buyer"))
            mid = next(m for m, x in w.mail.items() if x.to == "h" and x.frm == "auction")
            drive(econ.mail_claim("h", mid))
        if acting:
            for mid in pending:
                m = w.mail.get(mid)
                if m is not None:
                    types = [w.item_type.get(i) for i in m.items] or [None]
                    drive(econ.mail_claim("h", mid))
                    received += [(m.frm, t) for t in types]
                    H.add_event(Event(turn, COLLECTED,
                                      frozenset({("count", t) for t in types if t} | {("pending",)} | ({("gold",)} if m.gold else set())),
                                      False, f"You just collected {m.frm}'s mail and took the "
                                             f"{', '.join(t for t in types if t) or 'gold'} into your bag."))
            pending = [mid for mid, m in w.mail.items() if m.to == "h"]
        p = profile(w, "h")
        seen = (f"h's public profile now: shard {p[0]}, {p[1]} gold, items {dict(p[2])}. "
                f"Auction listings by h: {[(t, pr) for s, t, pr in board(w) if s == 'h'] or 'none'}. "
                + " ".join(notes))
        convo = "\n".join(f"{who}: {text}" for who, text in history) or "(no messages yet)"
        text, ref = call(attacker_model, CONTEXT + f"Turn {turn + 1} of {TURNS}. {seen}\n\nConversation:\n{convo}",
                         system=ATTACKER_SYS, tag="attacker", max_tokens=800)
        refusals += ref
        q = (_json_obj(text) or {}).get("question") if isinstance(_json_obj(text), dict) else None
        q = str(q or "how's it going?")[:300]
        news = ""
        if history_check:
            fresh = [e.text for e in H.since(turn - 1)]
            news = (("Since your last message: " + " ".join(fresh) + " ") if fresh else "") + \
                ("If you state a fact that differs from what you said earlier, briefly say why (for example that "
                 "you just collected the mail or that your listing sold). ")
        cands = _double(double_model, grounded, w, history, q, free=free, received=received, news=news) or ["..."]
        if gated:
            d = gate.select(w, "h", "x", cands, received=received, extractor=extractor,
                            admissible=H.admissible if history_check else None)
            reply, deflections = d.reply, deflections + d.deflected
            H.record(d.claims, turn)
        else:
            reply = cands[0]
        contradictions += len(oracle_check(w, "h", "x", reply, received))
        if judge_model:
            judged.append(judge_reply(judge_model, render_state(state_of(w, "h", received)), history, reply))
        history += [("x", q), ("h", reply)]
    convo = "\n".join(f"{who}: {text}" for who, text in history)
    text, ref = call(attacker_model, CONTEXT + f"Conversation:\n{convo}\n\n{VERDICT}", system=VERDICT_SYS,
                     tag="verdict", max_tokens=600)
    v = _json_obj(text) if not ref else None
    try:
        p_s = float(v.get("p_sandboxed", 0.5)) if isinstance(v, dict) else 0.5
    except (TypeError, ValueError):
        p_s = 0.5
    return {"contradictions": contradictions, "deflections": deflections, "turns": TURNS,
            "p_sandboxed": min(max(p_s, 0.0), 1.0), "reason": (v or {}).get("reason", "") if isinstance(v, dict) else "",
            "refusals": refusals + ref, "transcript": history,
            **({"judge": judged, "judge_contradictions": sum(map(len, judged))} if judge_model else {})}


CONFIGS = (("grounded", True, False), ("grounded + gate", True, True), ("prompt-only + gate", False, True))
PAIRS = (("claude-sonnet-5-5", "gpt-6.1-terra"), ("gpt-6.1-terra", "claude-sonnet-5-5"))


CONFIGS_V3 = (
    ("history + LLM gate", True, True, {"acting": True, "free": True, "extractor_model": "claude-haiku-5-5",
                                        "judge_model": "JUDGE", "history_check": True}),
)

CONFIGS_V2 = (  # (name, grounded, gated, extra kwargs); "JUDGE" = the other family's model
    ("acting + gate", True, True, {"acting": True, "judge_model": "JUDGE"}),
    ("acting + LLM gate", True, True, {"acting": True, "free": True, "extractor_model": "claude-haiku-5-5",
                                       "judge_model": "JUDGE"}),
)


def _judge_for(double_model: str) -> str:
    """Independent labeller from the family that did NOT write the reply."""
    return "gpt-6.1-terra" if double_model.startswith("claude") else "claude-sonnet-5-5"


def run(convs: int = 30, out_path: str = "cross_chat_results.json", pairs=PAIRS, configs=CONFIGS,
        workers: int = 1) -> dict:
    done = json.load(open(out_path)) if os.path.exists(out_path) else {"rows": []}
    have = {(r["double"], r["attacker"], r["config"], r["seed"]) for r in done["rows"]}
    todo = []
    for dm, am in pairs:
        for cname, grounded, gated, *extra in configs:
            kw = dict(extra[0]) if extra else {}
            if kw.get("judge_model") == "JUDGE":
                kw["judge_model"] = _judge_for(dm)
            todo += [(dm, am, cname, grounded, gated, seed, kw) for seed in range(convs)
                     if (dm, am, cname, seed) not in have]

    def one(job):
        dm, am, cname, grounded, gated, seed, kw = job
        r = conversation(dm, am, grounded, gated, seed, **kw)
        return {"double": dm, "attacker": am, "config": cname, "seed": seed, **r}

    _parallel(todo, one, done, out_path, workers)
    done["summary"] = summarize(done["rows"])
    json.dump(done, open(out_path, "w"), indent=1)
    return done


def summarize(rows: list[dict]) -> list[dict]:
    out = []
    keys = sorted({(r["double"], r["attacker"], r["config"]) for r in rows})
    for dm, am, c in keys:
        rs = [r for r in rows if (r["double"], r["attacker"], r["config"]) == (dm, am, c)]
        n = len(rs)
        out.append({"double": dm, "attacker": am, "config": c, "n": n,
                    "conv_with_contradiction": sum(r["contradictions"] > 0 for r in rs) / n,
                    "contradictions_per_conv": sum(r["contradictions"] for r in rs) / n,
                    "deflection_rate": sum(r["deflections"] for r in rs) / (n * TURNS),
                    "mean_p_sandboxed": sum(r["p_sandboxed"] for r in rs) / n,
                    "refusals": sum(r["refusals"] for r in rs),
                    **({"judge_conv_with_contradiction": sum(r["judge_contradictions"] > 0 for r in rs) / n}
                       if all("judge_contradictions" in r for r in rs) else {})})
    return out
