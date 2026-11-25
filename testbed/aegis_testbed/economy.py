"""Economy services with switchable, realistic flaws.

Each flaw reproduces one well-documented class of MMO economy exploit.  With
a flaw off, the service runs its *patched* form: validation and every write
of the operation sit in one transaction after the last yield.  With it on,
the service keeps the shape that real bugs have -- check-then-act across a
yield, a multi-store write split into separate transactions, a missing sign
or range check -- and nothing else changes, so a scenario that enables one
flaw attributes every violation to that flaw.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Callable

from .sched import Op
from .world import INT32_MAX, STORES, Char, Listing, Mail, World

FLAWS: dict[str, str] = {
    "trade_toctou": "trade validates at accept time, commits later without re-checking ownership",
    "sell_race": "vendor sell checks ownership, yields, then removes with an unchecked DELETE",
    "mail_nonatomic": "mail row is written before the sender's inventory is debited",
    "transfer_nonatomic": "shard transfer copies the character before deleting the source",
    "auction_race": "buyout and cancel both read 'active' and act without compare-and-set",
    "neg_amount": "no sign check on traded gold, and debits clamp at zero",
    "unchecked_add": "gold credits skip the cap check against a signed 32-bit column",
    "partial_rollback": "crash recovery restores character shards but not mail/auction/ledger",
}

VENDOR_PRICE = {"sword": 50, "potion": 5, "gem": 120, "shield": 70}


class EconomyError(Exception):
    """A request the (patched) service refuses."""


@dataclass
class Trade:
    shard: str
    a: str
    b: str
    offers: dict[str, tuple[tuple[str, ...], int]] = field(default_factory=dict)
    accepted: set[str] = field(default_factory=set)


# Loot drops and other system deliveries are not player mail and are never delayed.
SYSTEM_SENDERS = ("-mule1", "-mule2", "auction", "admin")


class Economy:
    # Vendor pricing.  "fixed": a constant per item type (footprint = the
    # seller only).  "global": the price falls with the number of items ever
    # sold to vendors -- a world-wide aggregate in every sale's footprint.
    price_mode = "fixed"
    # With "global" pricing, read the aggregate from this world instead of
    # our own (the router points S at R: aggregates over the exported view).
    aggregate_world: World | None = None
    share_aggregates = False
    # Delivery delay of mail between accounts (0 = immediate), as many games
    # hold item and gold mail for a while.  The same policy runs in both worlds.
    mail_delay = 0

    def __init__(self, world: World, flaws: frozenset[str] | set[str] | tuple = ()):
        flaws = frozenset(flaws)
        if unknown := flaws - FLAWS.keys():
            raise ValueError(f"unknown flaws: {sorted(unknown)}")
        self.w = world
        self.flaws = flaws
        self.trades: dict[str, Trade] = {}

    # ---------------------------------------------------------------- helpers
    def locate(self, cid: str) -> str | None:
        return self.w.locate(cid)

    def _atomic(self, fn: Callable, *args, default=False):
        try:
            with self.w.txn():
                return fn(*args)
        except EconomyError:
            return default

    def _adjust(self, shard: str, cid: str, delta: int) -> None:
        """Change a character's gold (inside a transaction)."""
        ch = self.w.char(shard, cid)
        if ch is None:
            raise EconomyError(f"no character {cid} on shard {shard}")
        new = ch.gold + delta
        if new < 0:
            if "neg_amount" not in self.flaws:
                raise EconomyError("insufficient gold")
            new = 0  # flawed "safety" clamp
        if new > INT32_MAX and "unchecked_add" not in self.flaws:
            raise EconomyError("gold cap exceeded")
        self.w.set_gold(shard, cid, new)

    # Aggregate reads made by the real world, per request scope; S replays
    # them for mirrored requests (set by the router when sharing aggregates).
    agg_replay: dict | None = None

    def _price(self, typ: str) -> int:
        if self.price_mode == "global":
            scope = self.w.scope
            if self.agg_replay is not None and scope in self.agg_replay:
                sold = self.agg_replay[scope]  # mirrored: read what R read
            else:
                src = self.aggregate_world or self.w
                sold = sum(e.kind == "sink_item" and e.reason == "vendor" for e in src.ledger)
                if self.share_aggregates and self.aggregate_world is None:
                    self.__dict__.setdefault("agg_reads", {})[scope] = sold
            return max(1, VENDOR_PRICE[typ] - sold // 2)
        return VENDOR_PRICE[typ]

    def _take(self, shard: str, cid: str, iid: str) -> None:
        if not self.w.remove_item(shard, cid, iid):
            raise EconomyError(f"{cid} does not hold {iid}")

    # ---------------------------------------------------- admin / faucets
    def create_char(self, shard: str, cid: str, gold: int = 0, items: tuple[str, ...] = ()) -> list[str]:
        if self.locate(cid) is not None:
            raise ValueError(f"character {cid} exists")
        w = self.w
        with w.txn():
            w.put_char(shard, cid, Char())
            if gold:
                w.mint_gold(gold, "grant")
                w.set_gold(shard, cid, gold)
            ids = [w.mint_item(t, "grant") for t in items]
            for iid in ids:
                w.add_item(shard, cid, iid)
        return ids

    # ------------------------------------------------------------ vendor sell
    def vendor_sell(self, shard: str, cid: str, iid: str) -> Op:
        w = self.w
        if "sell_race" in self.flaws:
            ch = w.char(shard, cid)
            if ch is None or iid not in ch.items:
                return False
            yield "sell:price-lookup"
            with w.txn():
                w.remove_item(shard, cid, iid)  # affected rows ignored
                price = self._price(w.item_type[iid])
                w.sink_item(iid, "vendor")
                w.mint_gold(price, "vendor")
                self._adjust(shard, cid, price)
            return True
        yield "sell:price-lookup"
        return self._atomic(self._sell_txn, shard, cid, iid)

    def _sell_txn(self, shard: str, cid: str, iid: str) -> bool:
        self._take(shard, cid, iid)
        price = self._price(self.w.item_type[iid])
        self.w.sink_item(iid, "vendor")
        self.w.mint_gold(price, "vendor")
        self._adjust(shard, cid, price)
        return True

    # ------------------------------------------------------------------- mail
    def mail_send(self, shard: str, frm: str, to: str, items: tuple[str, ...] = (), gold: int = 0) -> Op:
        w, items = self.w, tuple(items)
        if "mail_nonatomic" in self.flaws:
            ch = w.char(shard, frm)
            if ch is None or not set(items) <= ch.items or not 0 <= gold <= ch.gold:
                return None
            yield "mail:validate"
            with w.txn():
                mid = w.put_mail(Mail(to, frm, items, gold))
            yield "mail:commit-inventory"
            with w.txn():
                for iid in items:
                    w.remove_item(shard, frm, iid)
                if gold:
                    self._adjust(shard, frm, -gold)
            return mid
        yield "mail:validate"
        return self._atomic(self._mail_txn, shard, frm, to, items, gold, default=None)

    def _mail_txn(self, shard, frm, to, items, gold) -> int:
        if gold < 0:
            raise EconomyError("negative mail gold")
        for iid in items:
            self._take(shard, frm, iid)
        if gold:
            self._adjust(shard, frm, -gold)
        return self.w.put_mail(Mail(to, frm, items, gold, due=self.w.now + (self.mail_delay if frm != to and not frm.endswith(SYSTEM_SENDERS) else 0)))

    def mail_claim(self, cid: str, mid: str) -> Op:
        yield "mail:open"
        return self._atomic(self._claim_txn, cid, mid)

    def _claim_txn(self, cid: str, mid: str) -> bool:
        m = self.w.mail.get(mid)
        if m is None or m.to != cid or m.due > self.w.now:
            raise EconomyError("no such mail")
        shard = self.locate(cid)
        if shard is None:
            raise EconomyError(f"no character {cid}")
        for iid in m.items:
            self.w.add_item(shard, cid, iid)
        if m.gold:
            self._adjust(shard, cid, m.gold)
        self.w.del_mail(mid)
        return True

    # ------------------------------------------------------------------ trade
    def trade_open(self, shard: str, a: str, b: str) -> str:
        tid = self.w.alloc("t")
        self.trades[tid] = Trade(shard, a, b)
        return tid

    def trade_offer(self, tid: str, who: str, items: tuple[str, ...] = (), gold: int = 0) -> bool:
        t = self.trades[tid]
        if who not in (t.a, t.b):
            raise ValueError(f"{who} is not in trade {tid}")
        if gold < 0 and "neg_amount" not in self.flaws:
            return False
        ch = self.w.char(t.shard, who)
        if ch is None or not set(items) <= ch.items or gold > ch.gold:
            return False
        t.offers[who] = (tuple(items), gold)
        t.accepted.clear()
        return True

    def trade_accept(self, tid: str, who: str) -> bool:
        t = self.trades[tid]
        items, gold = t.offers.get(who, ((), 0))
        ch = self.w.char(t.shard, who)
        if ch is None or not set(items) <= ch.items or gold > ch.gold:
            return False
        t.accepted.add(who)
        return True

    def trade_execute(self, tid: str) -> Op:
        t = self.trades.get(tid)
        if t is None or t.accepted != {t.a, t.b}:
            return False
        del self.trades[tid]
        yield "trade:load"
        if "trade_toctou" in self.flaws:
            with self.w.txn():
                self._trade_moves(t, checked=False)
            return True
        return self._atomic(self._trade_moves, t, True)

    def trade_simple(self, shard: str, a: str, b: str, a_items: tuple[str, ...] = (), b_gold: int = 0) -> Op:
        """One whole trade as a single request: a gives items, b pays gold."""
        tid = self.trade_open(shard, a, b)
        ok = (self.trade_offer(tid, a, items=tuple(a_items)) and self.trade_offer(tid, b, gold=b_gold)
              and self.trade_accept(tid, a) and self.trade_accept(tid, b))
        if not ok:
            self.trades.pop(tid, None)
            return False
        return (yield from self.trade_execute(tid))

    def _trade_moves(self, t: Trade, checked: bool) -> bool:
        w = self.w
        for src, dst in ((t.a, t.b), (t.b, t.a)):
            items, gold = t.offers.get(src, ((), 0))
            if checked:
                if w.char(t.shard, src) is None or w.char(t.shard, dst) is None:
                    raise EconomyError("trade party left the shard")
                if gold < 0 and "neg_amount" not in self.flaws:
                    raise EconomyError("negative trade gold")
            for iid in items:
                if not w.remove_item(t.shard, src, iid) and checked:
                    raise EconomyError(f"{src} no longer holds {iid}")
                w.add_item(t.shard, dst, iid)
            if gold:
                self._adjust(t.shard, src, -gold)
                self._adjust(t.shard, dst, gold)
        return True

    # ---------------------------------------------------------------- auction
    def auction_list(self, shard: str, cid: str, iid: str, price: int) -> Op:
        yield "auction:list"
        return self._atomic(self._list_txn, shard, cid, iid, price, default=None)

    def _list_txn(self, shard, cid, iid, price) -> int:
        if price <= 0:
            raise EconomyError("bad price")
        self._take(shard, cid, iid)
        return self.w.put_listing(Listing(cid, iid, price))

    def auction_buyout(self, lid: str, buyer: str) -> Op:
        w = self.w
        if "auction_race" in self.flaws:
            l = w.auction.get(lid)
            if l is None or l.state != "active" or l.seller == buyer:
                return False
            shard = self.locate(buyer)
            if shard is None or w.char(shard, buyer).gold < l.price:
                return False
            item, price, seller = l.item, l.price, l.seller
            yield "auction:reserve"
            with w.txn():
                self._settle(lid, shard, buyer, item, price, seller)
            return True
        yield "auction:reserve"
        return self._atomic(self._buyout_txn, lid, buyer)

    def _buyout_txn(self, lid: str, buyer: str) -> bool:
        l = self.w.auction.get(lid)
        if l is None or l.state != "active" or l.seller == buyer:
            raise EconomyError("listing not available")
        shard = self.locate(buyer)
        if shard is None:
            raise EconomyError(f"no character {buyer}")
        self._settle(lid, shard, buyer, l.item, l.price, l.seller)
        return True

    def _settle(self, lid, shard, buyer, item, price, seller) -> None:
        self._adjust(shard, buyer, -price)
        self.w.add_item(shard, buyer, item)
        self.w.put_mail(Mail(seller, "auction", (), price))
        self.w.set_listing_state(lid, "sold")

    def auction_cancel(self, lid: str, cid: str) -> Op:
        w = self.w
        if "auction_race" in self.flaws:
            l = w.auction.get(lid)
            if l is None or l.state != "active" or l.seller != cid:
                return False
            item = l.item
            yield "auction:cancel"
            with w.txn():
                shard = self.locate(cid)
                w.add_item(shard, cid, item)
                w.set_listing_state(lid, "cancelled")
            return True
        yield "auction:cancel"
        return self._atomic(self._cancel_txn, lid, cid)

    def _cancel_txn(self, lid: str, cid: str) -> bool:
        l = self.w.auction.get(lid)
        if l is None or l.state != "active" or l.seller != cid:
            raise EconomyError("listing not cancellable")
        shard = self.locate(cid)
        if shard is None:
            raise EconomyError(f"no character {cid}")
        self.w.add_item(shard, cid, l.item)
        self.w.set_listing_state(lid, "cancelled")
        return True

    # ---------------------------------------------------------- shard transfer
    def transfer_char(self, cid: str, src: str, dst: str) -> Op:
        w = self.w
        if "transfer_nonatomic" in self.flaws:
            ch = w.char(src, cid)
            if ch is None or w.char(dst, cid) is not None:
                return False
            record = ch.copy()
            yield "transfer:read"
            with w.txn():
                w.put_char(dst, cid, record)
            yield "transfer:ack"
            with w.txn():
                w.del_char(src, cid)
            return True
        yield "transfer:read"
        return self._atomic(self._transfer_txn, cid, src, dst)

    def _transfer_txn(self, cid: str, src: str, dst: str) -> bool:
        ch = self.w.char(src, cid)
        if ch is None or self.w.char(dst, cid) is not None:
            raise EconomyError("bad transfer")
        self.w.put_char(dst, cid, ch)
        self.w.del_char(src, cid)
        return True

    # --------------------------------------------------------- crash recovery
    def server_restore(self, snap: dict) -> None:
        stores = ("shards",) if "partial_rollback" in self.flaws else STORES
        self.w.restore(snap, stores)
