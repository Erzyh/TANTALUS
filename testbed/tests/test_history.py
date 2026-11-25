"""Definition 5': history-consistent double."""
from aegis_testbed.chat import Claim, holds
from aegis_testbed.economy import Economy
from aegis_testbed.history import COLLECTED, SOLD, Event, History
from aegis_testbed.world import World

gems = lambda n: Claim("count", ("gem", n))
mention = lambda k: Claim("mention", (k,))


def test_unexplained_change_rejected_until_narrated():
    H = History()
    H.record([gems(1)], 2)
    H.add_event(Event(4, COLLECTED, frozenset({("count", "gem")}), False, ""))
    assert H.admissible([gems(1)])                       # unchanged: fine
    assert not H.admissible([gems(2)])                   # changed, not explained
    assert H.admissible([gems(2), mention(COLLECTED)])   # narrated in this reply
    H.record([mention(COLLECTED)], 4)
    assert H.admissible([gems(2)])                       # narrated earlier, after the event


def test_listener_caused_change_needs_no_narration():
    H = History()
    H.record([Claim("mail_from", ("x", False))], 1)
    H.add_event(Event(3, "mail_arrived", frozenset({("mail",)}), True, ""))
    assert H.admissible([Claim("mail_from", ("x", True))])


def test_narration_before_event_does_not_count_and_sold_counts_as_narration():
    H = History()
    H.record([Claim("gold", (100,)), mention(SOLD)], 1)
    H.add_event(Event(5, SOLD, frozenset({("gold",), ("selling",)}), False, ""))
    assert not H.admissible([Claim("gold", (150,))])
    assert H.admissible([Claim("gold", (150,)), Claim("sold", ("gem", 50))])


def test_inventory_and_mention_truth():
    w = World(); e = Economy(w)
    e.create_char("A", "h", gold=10, items=("gem", "potion"))
    assert holds(w, "h", Claim("inventory", (("gem", 1), ("potion", 1))))
    assert not holds(w, "h", Claim("inventory", (("potion", 1),)))   # "just a potion" omits the gem
    assert not holds(w, "h", mention(COLLECTED))                      # nothing collected
    assert holds(w, "h", mention(COLLECTED), received=[("x", "gem")])
    assert not holds(w, "h", mention(SOLD))


def test_mail_pending_truth():
    w = World(); e = Economy(w)
    e.create_char("A", "h", gold=10, items=())
    e.create_char("A", "x", gold=10, items=("gem",))
    from aegis_testbed.sched import drive
    gem = next(iter(w.char("A", "x").items))
    assert holds(w, "h", Claim("mail_pending", ("x", False)))
    drive(e.mail_send("A", "x", "h", (gem,), 0))
    assert holds(w, "h", Claim("mail_pending", ("x", True)))
