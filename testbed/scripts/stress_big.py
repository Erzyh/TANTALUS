"""Randomized concurrent stress test of Lemma 1 / Theorem 4 (export + migrate + recheck).

Many accounts run random request loops concurrently (seeded scheduler, so any
number of requests can be suspended at once, not only pairs).  The alphabet
adds auction_cancel and transfer_char (presence) to modelcheck's seven kinds.
After every completed request we check:
  I2  mirror_diff() == {}         (X_t within C u H)
  I1  every reader sees the same pi-view of every account / board / presence / mail
  I3  audit(R) == audit(S) == []
  I4m no mirrored request diverged (router.stats['divergences'])
Usage: python stress.py SEEDS [flaws...] [--midflag]
"""
import itertools, os, random, sys
sys.path.insert(0, __import__("os").path.join(__import__("os").path.dirname(os.path.abspath(__file__)), ".."))
from aegis_testbed.oracle import audit
from aegis_testbed.sched import Scheduler
from aegis_testbed.shadow import ShadowRouter, v_board, v_mail, v_presence, v_profile
from aegis_testbed.world import World

ACC = ["x"] + [f"h{i}" for i in range(10)]


def views_bad(r):
    bad = []
    for t in ACC:
        if len({v_profile(r, q, t) for q in ACC}) > 1:
            bad.append(f"profile({t})")
    if len({v_board(r, q) for q in ACC}) > 1:
        bad.append("board")
    if len({v_presence(r, q) for q in ACC}) > 1:
        bad.append("presence")
    for f, t in itertools.permutations(ACC, 2):
        if len({v_mail(r, q, f, t) for q in ACC}) > 1:
            bad.append(f"mail({f}->{t})")
    return bad


def pick(r, rng, me):
    w = r.world_of(me)
    sh = w.locate(me)
    if sh is None:
        return None
    ch = w.char(sh, me)
    own = sorted(ch.items)
    tgt = rng.choice([c for c in ACC if c != me])
    k = rng.choice(["sell", "mail_gold", "mail_item", "claim", "list", "buy", "cancel", "trade", "move"])
    if k == "sell" and own:
        return "vendor_sell", (sh, me, rng.choice(own))
    if k == "mail_gold" and ch.gold:
        return "mail_send", (sh, me, tgt, (), rng.randint(1, ch.gold))
    if k == "mail_item" and own:
        return "mail_send", (sh, me, tgt, (rng.choice(own),), 0)
    if k == "claim":
        mids = {m for m, x in w.mail.items() if x.to == me}
        if r.export and r.S is not None and me not in r.shadowed:
            mids |= {m for m, x in r.S.mail.items() if x.to == me and x.frm in r.shadowed}
        if mids:
            return "mail_claim", (me, rng.choice(sorted(mids)))
    if k == "list" and own:
        return "auction_list", (sh, me, rng.choice(own), rng.randint(1, 8))
    if k in ("buy", "cancel"):
        src = r.S if (r.S is not None and (me in r.shadowed or (r.export and tgt in r.shadowed))) else w
        seller = me if k == "cancel" else tgt
        ls = sorted(l for l, x in src.auction.items() if x.state == "active" and x.seller == seller)
        if ls:
            l = rng.choice(ls)
            return ("auction_cancel", (l, me)) if k == "cancel" else ("auction_buyout", (l, me))
    if k == "trade" and own:
        return "trade_simple", (sh, me, tgt, (rng.choice(own),), rng.randint(0, 3))
    if k == "move":
        return "transfer_char", (me, sh, "B" if sh == "A" else "A")
    return None


def run(seed, flaws, midflag=False, steps=12):
    rng = random.Random(seed)
    r = ShadowRouter(World(), flaws, export=True, migrate=True)
    for c in ACC:
        r.call("admin", "create_char", "A", c, rng.randint(3, 12), tuple(rng.choice(["sword", "gem", "potion"]) for _ in range(3)))
    fails = []
    flag_at = rng.randint(1, 8) if midflag else 0
    done = [0]
    if not midflag:
        r.flag("x", ["stress"])

    def check(tag):
        if r.S is None:
            return
        bad = [f"diff:{k}" for k in sorted(r.mirror_diff())] + views_bad(r)
        bad += [f"auditR:{v.kind}" for v in audit(r.R)] + [f"auditS:{v.kind}" for v in audit(r.S)]
        if r.stats["divergences"]:
            bad.append("divergence")
        if bad and not fails:
            fails.append((tag, bad, sorted(r.shadowed)))

    def player(me):
        prng = random.Random(f"{seed}/{me}")
        steps_me = 3 if me == "x" else steps
        for i in range(steps_me):
            if midflag and done[0] == flag_at and r.S is None:
                r.flag("x", ["stress"])
            req = pick(r, prng, me)
            if req is not None:
                try:
                    yield from r.request(me, req[0], *req[1])
                except Exception:
                    pass
                done[0] += 1
                check(f"{me}:{req[0]}{req[1]}@{i}")
            yield "think"

    s = Scheduler(seed=seed)
    for c in ACC:
        s.spawn(c, player(c))
    s.run()
    return fails, dict(r.stats)


if __name__ == "__main__":
    n = int(sys.argv[1])
    midflag = "--midflag" in sys.argv
    flaws = [f for f in sys.argv[2:] if not f.startswith("--")]
    nfail, agg = 0, {}
    first = None
    for seed in range(n):
        f, st = run(seed, flaws, midflag)
        for k in ("commit_conflicts", "taint_joins", "mirrored", "fork_window_conflicts"):
            agg[k] = agg.get(k, 0) + st.get(k, 0)
        if f:
            nfail += 1
            if first is None:
                first = (seed, f)
    print(f"seeds={n} flaws={flaws} midflag={midflag} failing_seeds={nfail} totals={agg}")
    if first:
        print("first failure:", first)
