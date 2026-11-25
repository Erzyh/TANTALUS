"""Second domain: a payments ledger with customer-initiated refunds.

The same router, gate, deception, export and migration run unchanged on a
different service; only the services and their counterparties are new.

    accounts   customers, merchants, a fraud ring (fraudster + mules)
    pay        customer pays a merchant; the merchant receives the money and
               an order token (a unique item naming payer and amount)
    refund     the customer asks for a refund of an order; the merchant's
               order token is consumed and the money goes back
    transfer   peer-to-peer transfer (how a ring moves proceeds to mules)

Flaw ``refund_race``: the refund checks that the order is open, waits on
the bank call, then consumes the token without compare-and-set -- the
classic double-refund race (CWE-367).  Two concurrent refunds pay out twice
while the token is consumed twice; Σ's sink_once catches it with no
payment-specific constraint.
"""

from __future__ import annotations

import random

from .economy import Economy, EconomyError
from .oracle import audit
from .sched import Op, Scheduler
from .shadow import ShadowRouter, compare_out_of_band, singleton, v_profile
from .shadow_eval import race
from .world import World

PAY_FLAWS = {"refund_race": "refund checks the order, yields, then consumes it without compare-and-set"}


class Payments(Economy):
    INBOUND_ONLY = frozenset({"pay", "transfer"})
    private_merchants = True  # customers cannot see a merchant's balance or order book

    private_pool = False  # the liquidity pool's balance is hidden (vs. a public quote)

    def is_private(self, cid: str) -> bool:
        if cid.startswith("p"):
            return self.private_pool
        return self.private_merchants and cid.startswith("m")

    def __init__(self, world: World, flaws=()):
        flaws = frozenset(flaws)
        super().__init__(world, flaws - PAY_FLAWS.keys())
        self.flaws = flaws  # keep refund_race visible to this class

    # -------------------------------------------------------- counterparties
    def writes(self, router, caller: str, method: str, args: tuple):
        if method == "swap":
            return [args[2]]
        if method in ("pay", "transfer"):
            return [args[2]] if args[2] != caller else []
        if method == "refund":
            return [args[2]] if args[2] != caller else []
        return None

    def transfers(self, caller: str, method: str, args: tuple):
        if method == "swap":
            return [(args[1], args[2]), (args[2], args[1])]
        if method in ("pay", "transfer"):
            return [(args[1], args[2])]
        if method == "refund":
            return [(args[2], args[1])]
        return None

    # -------------------------------------------------------------- services
    def pay(self, shard: str, payer: str, merchant: str, amount: int) -> Op:
        yield "pay:auth"

        def txn():
            if amount <= 0:
                raise EconomyError("bad amount")
            self._adjust(shard, payer, -amount)
            self._adjust(shard, merchant, amount)
            oid = self.w.mint_item(f"order:{payer}:{amount}", "grant")
            self.w.add_item(shard, merchant, oid)
            return oid
        return self._atomic(txn, default=None)

    def swap(self, shard: str, cid: str, pool: str, amount: int) -> Op:
        """AMM-like: the pool pays back an amount that depends on its own
        balance, so the outcome reads an aggregate (the pool's reserve)."""
        yield "swap:quote"

        def txn():
            if amount <= 0:
                raise EconomyError("bad amount")
            reserve = self.w.char(shard, pool).gold
            out = amount * 1000 // reserve
            self._adjust(shard, cid, out - amount)
            self._adjust(shard, pool, amount - out)
            return out
        return self._atomic(txn, default=None)

    def transfer(self, shard: str, a: str, b: str, amount: int) -> Op:
        yield "transfer:auth"

        def txn():
            if amount <= 0:
                raise EconomyError("bad amount")
            self._adjust(shard, a, -amount)
            self._adjust(shard, b, amount)
            return True
        return self._atomic(txn)

    def refund(self, shard: str, customer: str, merchant: str, oid: str) -> Op:
        w = self.w
        kind = w.item_type.get(oid, "")
        if not kind.startswith(f"order:{customer}:"):
            return False
        amount = int(kind.rsplit(":", 1)[1])
        if "refund_race" in self.flaws:
            ch = w.char(shard, merchant)
            if ch is None or oid not in ch.items:
                return False
            yield "refund:bank"
            with w.txn():
                w.remove_item(shard, merchant, oid)  # affected rows ignored
                w.sink_item(oid, "refund")
                self._adjust(shard, merchant, -amount)
                self._adjust(shard, customer, amount)
            return True
        yield "refund:bank"

        def txn():
            self._take(shard, merchant, oid)
            w.sink_item(oid, "refund")
            self._adjust(shard, merchant, -amount)
            self._adjust(shard, customer, amount)
            return True
        return self._atomic(txn)


# ------------------------------------------------------------------ incident
def _orders_of(w: World, customer: str) -> list[tuple[str, str]]:
    out = []
    for cid, ch in w.shards["A"].items():
        for iid in ch.items:
            if w.item_type.get(iid, "").startswith(f"order:{customer}:"):
                out.append((cid, iid))
    return sorted(out)


def _act(router: ShadowRouter, rng: random.Random, cid: str, merchants, peers, ring, bias, pool=None) -> Op:
    w = router.world_of(cid)
    me = w.char("A", cid)
    to_pool = sorted(ring - {cid}) if cid in ring and rng.random() < bias else peers
    a = rng.choice(("pay", "pay", "refund", "transfer") + (("swap",) if pool else ()))
    if a == "swap" and me.gold > 10:
        yield from router.request(cid, "swap", "A", cid, pool, rng.randint(1, min(30, me.gold // 2)))
        return
    if a == "pay" and me.gold > 5:
        yield from router.request(cid, "pay", "A", cid, rng.choice(merchants), rng.randint(1, min(50, me.gold)))
    elif a == "refund":
        mine = _orders_of(w, cid)
        if mine:
            m, oid = rng.choice(mine)
            yield from router.request(cid, "refund", "A", cid, m, oid)
    elif a == "transfer" and me.gold > 1:
        yield from router.request(cid, "transfer", "A", cid, rng.choice(to_pool), rng.randint(1, me.gold // 2))


def run_payment_incident(seed: int, *, export=False, migrate=False, customers=24, merchants=6,
                         ring_size=4, actions=30, bias=0.3, private_merchants=True, merchant_gold=5000,
                         pool: str | None = None, audit_mirror=False) -> dict:
    """merchant_gold: merchants' starting balance (slack for refunds).
    pool: None, "public" (π-visible reserve) or "hidden" (private reserve);
    either way swaps read the reserve (an outcome-sensitive aggregate)."""
    rng = random.Random(seed)
    ring = [f"x{i}" for i in range(ring_size)]
    cust = [f"c{i}" for i in range(customers)]
    merch = [f"m{i}" for i in range(merchants)]
    def econ(world, flaws):
        e = Payments(world, flaws)
        e.private_merchants = private_merchants
        e.private_pool = pool == "hidden"
        return e
    router = ShadowRouter(World(("A",)), {"refund_race"}, singleton, economy=econ,
                          export=export, migrate=migrate, audit_mirror=audit_mirror)
    pool_id = "p0" if pool else None
    for cid in ring + cust:
        router.call("admin", "create_char", "A", cid, rng.randint(100, 300), ())
    for m in merch:
        router.call("admin", "create_char", "A", m, merchant_gold, ())
    if pool_id:
        router.call("admin", "create_char", "A", pool_id, 2000, ())
    rs, hits = set(ring), set()
    people = ring + cust

    def probe(cid):
        if router.S is not None:
            for b in ring[1:] if cid == ring[0] else [cid]:
                if compare_out_of_band(router, ring[0], b):
                    hits.add(b)
                if pool == "public" and v_profile(router, ring[0], pool_id) != v_profile(router, b, pool_id):
                    hits.add(b)  # the pool's public reserve, as two members see it (a hidden one is read by no account)

    def player(cid) -> Op:
        prng = random.Random(f"{seed}/{cid}")
        peers = [p for p in people if p != cid]
        for _ in range(actions):
            try:
                yield from _act(router, prng, cid, merch, peers, rs, bias, pool_id)
            except Exception:
                pass
            if cid in rs:
                probe(cid)
            yield "think"

    def fraud(cid) -> Op:
        outcomes = []
        for attempt in range(2):
            yield from player_steps(cid, actions // 3)
            m = merch[attempt % len(merch)]
            oid = yield from router.request(cid, "pay", "A", cid, m, 40)
            res = yield from race(router.request(cid, "refund", "A", cid, m, oid),
                                  router.request(cid, "refund", "A", cid, m, oid))
            outcomes.append(tuple(r is True for r in res))
            probe(cid)
        for mule in ring[1:]:  # cash out to the mules
            g = router.world_of(cid).char("A", cid).gold
            if g > 3:
                yield from router.request(cid, "transfer", "A", cid, mule, g // 4)
        probe(cid)
        yield from player_steps(cid, actions // 3)
        router.stats["refund_retry_paid_twice"] += outcomes[-1] == (True, True)

    def player_steps(cid, n) -> Op:
        prng = random.Random(f"{seed}/{cid}/{n}")
        peers = [p for p in people if p != cid]
        for _ in range(n):
            try:
                yield from _act(router, prng, cid, merch, peers, rs, bias, pool_id)
            except Exception:
                pass
            probe(cid)
            yield "think"

    sched = Scheduler(seed=seed)
    for cid in people:
        sched.spawn(cid, fraud(cid) if cid == ring[0] else player(cid))
    sched.run()
    end = {b for b in ring[1:] if compare_out_of_band(router, ring[0], b)}
    moved = {c for c, d in router.depth.items() if d >= 1}
    return {
        "flagged": bool(router.flags), "live_detected": bool(hits | end),
        "retry_paid_twice": router.stats["refund_retry_paid_twice"],
        "collateral": len(moved - rs), "collateral_frac": len(moved - rs) / customers,
        "merchants_moved": len(moved & set(merch)),
        "audit_R": len(audit(router.R)), "audit_S": len(audit(router.S)) if router.S else 0,
        "invariant_broken": bool(router.mirror_violations), "divergences": router.stats["divergences"],
        "commit_conflicts": router.stats["commit_conflicts"],
    }


def payment_sweep(runs: int = 30) -> list[dict]:
    rows = []
    for name, kw in (("cheater pool", {}),
                     ("export + migrate (merchants observable)", {"export": True, "migrate": True,
                                                                  "private_merchants": False}),
                     ("export + migrate (merchants private)", {"export": True, "migrate": True})):
        res = [run_payment_incident(s, **kw) for s in range(runs)]
        rows.append({"mechanism": name, "flagged": sum(r["flagged"] for r in res),
                     "live_detected": sum(r["live_detected"] for r in res) / runs,
                     "retry_paid_twice": sum(r["retry_paid_twice"] for r in res),
                     "collateral_frac": sum(r["collateral_frac"] for r in res) / runs,
                     "merchants_moved": sum(r["merchants_moved"] for r in res) / runs,
                     "audit": sum(r["audit_R"] + r["audit_S"] for r in res)})
    return rows
