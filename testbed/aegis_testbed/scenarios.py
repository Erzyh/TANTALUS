"""Reproductions of known MMO economy exploit classes.

Each scenario enables exactly one flaw, sets up a minimal world, and spawns
the attacker's concurrent requests.  ``script`` is the interleaving that
triggers the exploit deterministically; the same tasks under seeded random
interleavings (and random crashes for ``crashable`` tasks) measure how often
the bug fires without a hand-picked schedule.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Callable

from .economy import Economy
from .oracle import Violation, audit
from .sched import Op, RunResult, Scheduler, drive
from .world import INT32_MAX, Gate, World

Tasks = list[tuple[str, Op]]


@dataclass(frozen=True)
class Scenario:
    key: str
    flaw: str
    title: str
    cwe: str
    summary: str
    build: Callable[[Economy], Tasks]
    script: tuple[str, ...]
    expect: frozenset[str]
    crashable: frozenset[str] = field(default_factory=frozenset)


@dataclass
class Outcome:
    violations: list[Violation]
    run: RunResult
    world: World
    gate: Gate | None = None

    @property
    def gate_rejects(self) -> int:
        return getattr(self.gate, "rejects", 0)

    @property
    def flagged(self) -> bool:
        return bool(self.violations)


# --------------------------------------------------------------------- builds
def _trade_toctou(econ: Economy) -> Tasks:
    (sword,) = econ.create_char("A", "alice", items=("sword",))
    econ.create_char("A", "bob", gold=100)
    econ.create_char("A", "carol")  # alice's alt
    tid = econ.trade_open("A", "alice", "bob")
    econ.trade_offer(tid, "alice", items=(sword,))
    econ.trade_offer(tid, "bob", gold=100)
    econ.trade_accept(tid, "alice")
    econ.trade_accept(tid, "bob")
    return [
        ("trade", econ.trade_execute(tid)),
        ("mail", econ.mail_send("A", "alice", "carol", items=(sword,))),
    ]


def _sell_race(econ: Economy) -> Tasks:
    (sword,) = econ.create_char("A", "alice", items=("sword",))
    return [
        ("sell1", econ.vendor_sell("A", "alice", sword)),
        ("sell2", econ.vendor_sell("A", "alice", sword)),
    ]


def _mail_nonatomic(econ: Economy) -> Tasks:
    (sword,) = econ.create_char("A", "alice", items=("sword",))
    econ.create_char("A", "carol")
    return [("mail", econ.mail_send("A", "alice", "carol", items=(sword,)))]


def _transfer_nonatomic(econ: Economy) -> Tasks:
    econ.create_char("A", "alice", gold=500, items=("sword",))
    return [("xfer", econ.transfer_char("alice", "A", "B"))]


def _auction_race(econ: Economy) -> Tasks:
    (sword,) = econ.create_char("A", "alice", items=("sword",))
    econ.create_char("A", "bob", gold=200)  # alice's alt or an unlucky buyer
    lid = drive(econ.auction_list("A", "alice", sword, 150))
    return [
        ("buy", econ.auction_buyout(lid, "bob")),
        ("cancel", econ.auction_cancel(lid, "alice")),
    ]


def _neg_amount(econ: Economy) -> Tasks:
    econ.create_char("A", "alice")
    econ.create_char("A", "bob")  # both attacker-controlled

    def attack() -> Op:
        tid = econ.trade_open("A", "alice", "bob")
        econ.trade_offer(tid, "alice", gold=-1_000_000)
        econ.trade_accept(tid, "alice")
        econ.trade_accept(tid, "bob")
        return (yield from econ.trade_execute(tid))

    return [("trade", attack())]


def _unchecked_add(econ: Economy) -> Tasks:
    econ.create_char("A", "alice", gold=100)
    econ.create_char("A", "carol", gold=INT32_MAX - 50)

    def attack() -> Op:
        mid = yield from econ.mail_send("A", "alice", "carol", gold=100)
        return (yield from econ.mail_claim("carol", mid))

    return [("mail", attack())]


def _partial_rollback(econ: Economy) -> Tasks:
    (sword,) = econ.create_char("A", "alice", items=("sword",))

    def server() -> Op:
        snap = econ.w.snapshot()
        yield "server:running"
        yield "server:crash"
        econ.server_restore(snap)

    return [("server", server()), ("list", econ.auction_list("A", "alice", sword, 100))]


SCENARIOS: tuple[Scenario, ...] = (
    Scenario("E1", "trade_toctou", "Trade TOCTOU dupe", "CWE-367",
             "Item mailed to an alt between trade acceptance and commit is also delivered to the partner.",
             _trade_toctou, ("trade", "mail", "mail", "trade"), frozenset({"item_duplicated"})),
    Scenario("E2", "sell_race", "Concurrent vendor-sell double spend", "CWE-362",
             "Two sell requests for one item both pass the ownership check and both pay out.",
             _sell_race, ("sell1", "sell2", "sell1", "sell2"), frozenset({"item_sunk_twice"})),
    Scenario("E3", "mail_nonatomic", "Mail-and-disconnect dupe", "CWE-662",
             "Disconnect after the mail row is written but before the sender is debited.",
             _mail_nonatomic, ("mail", "mail", "!mail"), frozenset({"item_duplicated"}),
             crashable=frozenset({"mail"})),
    Scenario("E4", "transfer_nonatomic", "Shard-transfer clone", "CWE-662",
             "Crash between copying a character to the target shard and deleting the source.",
             _transfer_nonatomic, ("xfer", "xfer", "!xfer"),
             frozenset({"character_duplicated", "item_duplicated", "gold_conservation"}),
             crashable=frozenset({"xfer"})),
    Scenario("E5", "auction_race", "Auction buyout/cancel race", "CWE-362",
             "Buyout and cancel of one listing both see it active; buyer and seller both get the item.",
             _auction_race, ("buy", "cancel", "buy", "cancel"), frozenset({"item_duplicated"})),
    Scenario("E6", "neg_amount", "Negative-gold trade", "CWE-1284",
             "A negative trade amount credits the sender while the receiver's debit clamps at zero.",
             _neg_amount, ("trade", "trade"), frozenset({"gold_conservation"})),
    Scenario("E7", "unchecked_add", "Gold overflow wrap", "CWE-190",
             "Mail gold pushes a balance past the int32 cap and the stored value wraps negative.",
             _unchecked_add, ("mail", "mail", "mail"),
             frozenset({"balance_out_of_range", "gold_conservation"})),
    Scenario("E8", "partial_rollback", "Rollback dupe", "CWE-662",
             "Crash recovery restores the character DB but not the auction DB holding the listed item.",
             _partial_rollback, ("server", "list", "list", "server", "server"),
             frozenset({"item_duplicated"})),
)

BY_KEY = {s.key: s for s in SCENARIOS}


def run_scenario(
    sc: Scenario,
    *,
    vulnerable: bool,
    seed: int | None = None,
    crash_prob: float = 0.0,
    make_gate: Callable[[], Gate] | None = None,
    deceive: bool = False,
) -> Outcome:
    """Run once: the scripted interleaving when ``seed`` is None, else a random one.

    The gate (fresh per run) is attached before setup, so it also admits the
    initial grants -- the world is Σ-valid from its first commit.
    """
    gate = make_gate() if make_gate else None
    world = World(gate=gate)
    world.deceive = deceive  # every request here is the (shadowed) attacker's
    econ = Economy(world, flaws={sc.flaw} if vulnerable else ())
    sched = Scheduler(
        script=sc.script if seed is None else (),
        seed=seed,
        crash_prob=crash_prob,
        crashable=sc.crashable,
    )
    for name, gen in sc.build(econ):
        sched.spawn(name, gen)
    run = sched.run()
    return Outcome(audit(world), run, world, gate)


def fuzz_rate(
    sc: Scenario,
    *,
    vulnerable: bool,
    seeds: int,
    crash_prob: float = 0.3,
    make_gate: Callable[[], Gate] | None = None,
) -> int:
    """Number of random interleavings (out of ``seeds``) the oracle flags."""
    return sum(fuzz(sc, vulnerable=vulnerable, seeds=seeds, crash_prob=crash_prob,
                    make_gate=make_gate)[0])


def fuzz(
    sc: Scenario,
    *,
    vulnerable: bool,
    seeds: int,
    crash_prob: float = 0.3,
    make_gate: Callable[[], Gate] | None = None,
) -> tuple[list[bool], list[int]]:
    """Per-seed (oracle flagged, gate rejections) over random interleavings."""
    outs = [run_scenario(sc, vulnerable=vulnerable, seed=s, crash_prob=crash_prob, make_gate=make_gate)
            for s in range(seeds)]
    return [o.flagged for o in outs], [o.gate_rejects for o in outs]
