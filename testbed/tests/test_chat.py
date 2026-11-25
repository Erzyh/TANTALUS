import sys

import pytest

from aegis_testbed.chat import Claim, ClaimGate, extract, holds
from aegis_testbed.chat_eval import CONFIGS, chat_sweep, conversation, oracle_check
from aegis_testbed.economy import Economy
from aegis_testbed.sched import drive
from aegis_testbed.world import World


@pytest.fixture
def world():
    w = World()
    econ = Economy(w)
    econ.create_char("A", "x", gold=50, items=("gem",))
    items = econ.create_char("A", "h", gold=120, items=("sword", "sword", "potion"))
    drive(econ.auction_list("A", "h", items[2], 40))
    return w


@pytest.mark.parametrize("text,claims", [
    ("I have 120 gold", [Claim("gold", (120,))]),
    ("I have 2 swords", [Claim("count", ("sword", 2))]),
    ("I don't have a gem", [Claim("count", ("gem", 0))]),
    ("I'm on shard A", [Claim("shard", ("A",))]),
    ("I'm selling a potion for 40", [Claim("selling", ("potion", 40))]),
    ("I'm not selling anything", [Claim("selling_none", ())]),
    ("yeah I got your mail, thanks", [Claim("mail_from", ("x", True))]),
])
def test_extractor_parses_controlled_forms(text, claims):
    got, rest = extract(text, "x")
    assert got == claims and not rest


def test_unparsed_factual_content_is_flagged():
    _, rest = extract("lol nice, been farming for 3 hours", "x")
    assert rest


def test_holds_against_world(world):
    assert holds(world, "h", Claim("gold", (120,)))
    assert holds(world, "h", Claim("count", ("sword", 2)))
    assert holds(world, "h", Claim("selling", ("potion", 40)))
    assert not holds(world, "h", Claim("selling_none", ()))
    assert not holds(world, "h", Claim("mail_from", ("x", True)))


def test_gate_admits_first_true_candidate_or_deflects(world):
    gate = ClaimGate()
    d = gate.select(world, "h", "x", ["I have 999 gold", "I have 120 gold"])
    assert d.reply == "I have 120 gold" and d.tried == 2 and not d.deflected
    d = gate.select(world, "h", "x", ["I have 999 gold", "I have 5 gold, been on for 3 hours"])
    assert d.deflected and not extract(d.reply, "x")[0] and not extract(d.reply, "x")[1]


def test_oracle_flags_false_claims(world):
    assert oracle_check(world, "h", "x", "I have 999 gold") != []
    assert oracle_check(world, "h", "x", "I have 120 gold and 2 swords") == []


@pytest.mark.parametrize("name,make,gated", CONFIGS, ids=[c[0] for c in CONFIGS])
def test_gated_conversations_never_contradict(name, make, gated):
    for seed in range(30):
        r = conversation(make, gated, seed)
        if gated:
            assert r["contradictions"] == 0, seed


def test_prompt_only_baseline_drifts():
    rows = {r["config"]: r for r in chat_sweep(40)}
    assert rows["prompt-only"]["detected"] > 30
    assert rows["grounded + gate"]["deflection_rate"] < rows["prompt-only + gate"]["deflection_rate"]


def test_chat_module_does_not_require_the_sdk():
    assert "anthropic" not in sys.modules
