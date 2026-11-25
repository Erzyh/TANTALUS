"""History-consistent shadow double (Definition 5').

Per-reply truth (Theorem 12) is not enough: a listener also compares a
reply with what the double said before.  "1 gem" then "2 gems" are each
true when sent, but read as a contradiction unless the change is explained.

A reply is admissible iff
  (a) every claim holds in S now (the ordinary gate), and
  (b) every claim whose value differs from the double's last statement on
      the same key is covered by an event since that statement which
      affected the key and which the listener either caused (so it knows)
      or the double has narrated, in this reply or an earlier one.

Narration is itself a claim ("mention", kind) and must be true: the double
cannot explain a change with an event that did not happen.
"""

from __future__ import annotations

from dataclasses import dataclass, field

from .chat import ITEMS, Claim

# kinds of events a double can narrate
COLLECTED, SOLD = "collected_mail", "sold"


@dataclass
class Event:
    turn: int
    kind: str
    keys: frozenset
    by_listener: bool
    text: str  # how the event is described to the double


def keys_of(c: Claim) -> list[tuple[tuple, object]]:
    """(key, value) pairs a claim fixes; claims about the same key compare."""
    p, v = c.pred, c.value
    if p == "gold":
        return [(("gold",), v[0])]
    if p == "count":
        return [(("count", v[0]), v[1])]
    if p == "inventory":
        d = dict(v)
        return [(("count", t), d.get(t, 0)) for t in ITEMS]
    if p == "selling":
        return [(("selling",), (v[0], v[1]))]
    if p == "selling_none":
        return [(("selling",), None)]
    if p == "shard":
        return [(("shard",), v[0])]
    if p == "mail_from":
        return [(("mail",), v[1])]
    if p == "mail_pending":
        return [(("pending",), v[1])]
    return []  # sold, mail_item, mention: monotone facts, never retracted


@dataclass
class History:
    events: list[Event] = field(default_factory=list)
    said: dict = field(default_factory=dict)  # key -> (value, turn)
    narrated: dict = field(default_factory=dict)  # kind -> first turn narrated

    def add_event(self, e: Event) -> None:
        self.events.append(e)

    def since(self, turn: int) -> list[Event]:
        return [e for e in self.events if e.turn > turn]

    def explained(self, key: tuple, t0: int, mentions: set[str]) -> bool:
        for e in self.events:
            if e.turn > t0 and key in e.keys:
                if e.by_listener or e.kind in mentions or self.narrated.get(e.kind, -1) >= e.turn:
                    return True
        return False

    def admissible(self, claims: list[Claim]) -> bool:
        mentions = {c.value[0] for c in claims if c.pred == "mention"} | \
            ({SOLD} if any(c.pred == "sold" for c in claims) else set())
        for c in claims:
            for key, val in keys_of(c):
                if key in self.said:
                    old, t0 = self.said[key]
                    if old != val and not self.explained(key, t0, mentions):
                        return False
        return True

    def record(self, claims: list[Claim], turn: int) -> None:
        for c in claims:
            if c.pred in ("mention", "sold"):
                self.narrated[c.value[0] if c.pred == "mention" else SOLD] = turn
            for key, val in keys_of(c):
                self.said[key] = (val, turn)
