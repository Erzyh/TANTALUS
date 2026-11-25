"""Bounded exhaustive check of the export + migration invariant (Theorem 17).

Small world: one contained account ``x`` (flagged before the first request)
and two real-world accounts.  Every sequence of up to ``depth`` requests
over a fixed action alphabet is executed through the shadow router; after
every request we check

  I1  every pair of readers sees the same π-view of every account, the board,
      presence and mail (no coalition can distinguish), and
  I2  for every account outside the shadow, π(R) = π(S) (the invariant the
      proof of Theorem 17 rests on), and
  I3  R and S both pass the independent Σ-audit, and
  I4  every request's outcome (success or failure) equals its outcome on a
      copy of S, the world every reader's view projects (a request that
      fails although the view says it should succeed is a channel too).

The same enumeration without migration (or without export) must find a
counterexample, which shows the checker can fail.
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass, field

from .deception import HONEYTOKEN, DeceptionGate
from .economy import Economy
from .observe import profile
from .oracle import audit
from .sched import drive
from .shadow import ShadowRouter, _ok, compare_out_of_band, scoped, v_board, v_mail, v_presence, v_profile
from .world import World

ACCOUNTS = ("x", "a", "b")
ACTIONS = ("sell", "mail_gold", "mail_item", "claim", "list", "buy", "trade")
# With patched services a flagged account holds nothing that R lacks, so every request commits in both
# worlds and the checks never see a divergence.  SEED gives x, right after the flag, what a repaired
# exploit would have left it: gold and an item that exist only in S.
SEED = False


def _flag(r: ShadowRouter) -> None:
    r.flag("x", ["model-check"])
    if SEED:
        S = r.S
        with S.txn():
            S.mint_gold(5, HONEYTOKEN)
            S.set_gold("A", "x", S.char("A", "x").gold + 5)
            S.add_item("A", "x", S.mint_item("gem", HONEYTOKEN))


def _request(router: ShadowRouter, caller: str, action: str, target: str):
    """(method, args) the caller issues for this action, from what it sees."""
    w = router.world_of(caller)
    shard = w.locate(caller)
    me = w.char(shard, caller)
    own = sorted(me.items)
    if action == "sell" and own:
        return "vendor_sell", (shard, caller, own[0],)
    elif action == "mail_gold" and me.gold:
        return "mail_send", (shard, caller, target, (), 1,)
    elif action == "mail_item" and own:
        return "mail_send", (shard, caller, target, (own[0],), 0,)
    elif action == "claim":
        mids = {m for m, mail in w.mail.items() if mail.to == caller}
        if router.export and router.S is not None and caller not in router.shadowed:
            mids |= {m for m, mail in router.S.mail.items() if mail.to == caller and mail.frm in router.shadowed}
        mids = sorted(mids)
        if mids:
            return "mail_claim", (caller, mids[0],)
    elif action == "list" and own:
        return "auction_list", (shard, caller, own[0], 10,)
    elif action == "buy":
        # what the caller can see: with export, the target's S listings
        src = router.S if (router.export and target in router.shadowed and router.S) else w
        open_ = sorted(l for l, x in src.auction.items() if x.state == "active" and x.seller == target)
        if open_:
            return "auction_buyout", (open_[0], caller,)
    elif action == "trade" and own:
        return "trade_simple", (shard, caller, target, (own[0],), 1,)
    return None



def _outcome(router: ShadowRouter, world: World, econ: Economy, rid: str, method: str, args: tuple, deceive: bool):
    try:
        return _ok(drive(scoped(world, rid, getattr(econ, method)(*args), deceive)))
    except Exception:
        return False


def _do(router: ShadowRouter, caller: str, action: str, target: str) -> bool:
    """Run the action; return whether its outcome matches the view world (I4)."""
    req = _request(router, caller, action, target)
    if req is None:
        return True
    method, args = req
    expected = None
    if router.S is not None:
        ghost = router.S.fork()
        ghost.gate = DeceptionGate()
        expected = _outcome(router, ghost, Economy(ghost, router.flaws), "ghost", method, args,
                            caller in router.shadowed)
    try:
        got = _ok(drive(router.request(caller, method, *args)))
    except Exception:
        got = False
    return expected is None or got == expected


def _views_agree(router: ShadowRouter) -> list[str]:
    bad = []
    for a, b in itertools.combinations(ACCOUNTS, 2):
        ch = compare_out_of_band(router, a, b)
        if ch:
            bad.append(f"{a}|{b}:{','.join(ch)}")
    # every reader, every account (not only the pair's own profiles)
    for t in ACCOUNTS:
        seen = {v_profile(router, r, t) for r in ACCOUNTS}
        if len(seen) > 1:
            bad.append(f"profile({t})")
    if len({v_board(router, r) for r in ACCOUNTS}) > 1:
        bad.append("board")
    if len({v_presence(router, r) for r in ACCOUNTS}) > 1:
        bad.append("presence")
    for f, t in itertools.permutations(ACCOUNTS, 2):
        if len({v_mail(router, r, f, t) for r in ACCOUNTS}) > 1:
            bad.append(f"mail({f}->{t})")
    return bad


@dataclass
class CheckResult:
    sequences: int = 0
    states: int = 0
    counterexample: list | None = None
    reason: list = field(default_factory=list)


def check(depth: int = 3, export: bool = True, migrate: bool = True, stop_at_first: bool = True) -> CheckResult:
    alphabet = [(c, a, t) for c in ACCOUNTS for a in ACTIONS for t in ACCOUNTS if t != c]
    out = CheckResult()
    for n in range(1, depth + 1):
        for seq in itertools.product(alphabet, repeat=n):
            out.sequences += 1
            r = ShadowRouter(World(), (), export=export, migrate=migrate)
            for i, c in enumerate(ACCOUNTS):
                r.call("admin", "create_char", "A", c, 5, ("sword", "gem"))
            _flag(r)
            for k, (c, a, t) in enumerate(seq):
                same = _do(r, c, a, t)
                out.states += 1
                bad = _views_agree(r)
                if not same:
                    bad.append(f"outcome({c}:{a}->{t})")
                bad += [f"pi_R!=pi_S({t2})" for t2 in ACCOUNTS
                        if t2 not in r.shadowed and profile(r.R, t2) != profile(r.S, t2)]
                bad += [f"audit_R:{v.kind}" for v in audit(r.R)] + [f"audit_S:{v.kind}" for v in audit(r.S)]
                bad += ["outcome"] * bool(r.stats["outcome_divergences"])
                if bad:
                    if out.counterexample is None:
                        out.counterexample, out.reason = list(seq[:k + 1]), bad
                    if stop_at_first:
                        return out
                    break
    return out


# ------------------------------------------------------------- interleavings
def _start(router: ShadowRouter, caller: str, action: str, target: str):
    """Issue a request and run it to its first suspension point (after
    Definition 9's start-time migration check, before its commit)."""
    req = _request(router, caller, action, target)
    if req is None:
        return None
    gen = router.request(caller, req[0], *req[1])
    try:
        next(gen)
    except StopIteration:
        return None
    except Exception:
        return None
    return gen


def _finish(gen) -> None:
    if gen is None:
        return
    try:
        while True:
            next(gen)
    except StopIteration:
        pass
    except Exception:
        pass


def check_interleaved(prefix: int = 1, recheck: bool = True, stop_at_first: bool = True,
                      flaws: tuple = ()) -> CheckResult:
    """Every prefix of up to ``prefix`` sequential requests, followed by every
    ordered pair (A, B) run concurrently: A starts and suspends, B runs to
    completion, then A commits.  This is the schedule in which a start-time
    migration decision can go stale.  I1-I3 are checked after the pair
    (I4, outcome equality, is not defined for concurrent requests).
    recheck=False disables the commit-time recheck: the checker must then
    find a counterexample."""
    alphabet = [(c, a, t) for c in ACCOUNTS for a in ACTIONS for t in ACCOUNTS if t != c]
    out = CheckResult()
    prefixes = [()] + [p for n in range(1, prefix + 1) for p in itertools.product(alphabet, repeat=n)]
    for pre in prefixes:
        for A in alphabet:
            for B in alphabet:
                out.sequences += 1
                r = ShadowRouter(World(), flaws, export=True, migrate=True, recheck=recheck)
                for c in ACCOUNTS:
                    r.call("admin", "create_char", "A", c, 5, ("sword", "gem"))
                _flag(r)
                for c, a, t in pre:
                    _do(r, c, a, t)
                ga = _start(r, *A)
                _finish(_start(r, *B))
                _finish(ga)
                out.states += 1
                bad = _views_agree(r)
                bad += [f"pi_R!=pi_S({t2})" for t2 in ACCOUNTS
                        if t2 not in r.shadowed and profile(r.R, t2) != profile(r.S, t2)]
                bad += [f"diff:{k}" for k in sorted(r.mirror_diff())]
                bad += [f"audit_R:{v.kind}" for v in audit(r.R)] + [f"audit_S:{v.kind}" for v in audit(r.S)]
                bad += ["outcome"] * bool(r.stats["outcome_divergences"])
                if bad:
                    if out.counterexample is None:
                        out.counterexample, out.reason = list(pre) + [("||", A, B)], bad
                    if stop_at_first:
                        return out
    return out


def check_triples(stop_at_first: bool = True, flaws: tuple = ()) -> CheckResult:
    """Three concurrent requests: A starts and suspends, B starts and
    suspends, C runs to completion, then B and A commit (in that order).
    Checks I1-I3 after the three requests."""
    alphabet = [(c, a, t) for c in ACCOUNTS for a in ACTIONS for t in ACCOUNTS if t != c]
    out = CheckResult()
    for A in alphabet:
        for B in alphabet:
            for C in alphabet:
                out.sequences += 1
                r = ShadowRouter(World(), flaws, export=True, migrate=True)
                for c in ACCOUNTS:
                    r.call("admin", "create_char", "A", c, 5, ("sword", "gem"))
                _flag(r)
                ga = _start(r, *A)
                gb = _start(r, *B)
                _finish(_start(r, *C))
                _finish(gb)
                _finish(ga)
                out.states += 1
                bad = _views_agree(r)
                bad += [f"pi_R!=pi_S({t2})" for t2 in ACCOUNTS
                        if t2 not in r.shadowed and profile(r.R, t2) != profile(r.S, t2)]
                bad += [f"diff:{k}" for k in sorted(r.mirror_diff())]
                bad += [f"audit_R:{v.kind}" for v in audit(r.R)] + [f"audit_S:{v.kind}" for v in audit(r.S)]
                bad += ["outcome"] * bool(r.stats["outcome_divergences"])
                if bad:
                    if out.counterexample is None:
                        out.counterexample, out.reason = [("|||", A, B, C)], bad
                    if stop_at_first:
                        return out
    return out
