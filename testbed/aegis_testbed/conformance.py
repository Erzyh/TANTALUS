"""Run-time conformance of the Python router to the Lean model (formal/Mirror.lean).

The Lean development proves the mirror invariant and single-world
realizability for an abstract router whose steps are ``move``, ``shadow``,
``real``, ``reroute`` and reads.  This module checks, while the real router
runs, that each of its transitions is such a step with the step's guards:

``both`` (Definitions 2 and 3)
    A request of a caller outside C runs in R and in S in step, and a request
    served from S is also executed in R when it commits.  Whenever such a
    request commits in both worlds the invariant must hold right after (the
    write guard ``hw``), and the caller receives what its execution in S returned.
``real`` / ``reroute`` (Definition 3, requests that were in flight at the fork)
    When the router executes a request in S at its commit point, the same
    request is executed here on an independent copy of S taken just before,
    with a fresh economy and a freshly bound gate.  The router's S must end in
    the same state, with the same outcome (the mirror is the server's atomic
    execution, ``S' = upd (run q S)``), and the outcome finally returned to the
    caller must be that outcome (guard ``ho``, and the label of ``reroute``).
``real``, ``shadow`` (Definitions 2 and 3)
    Right after every commit in R of a validated request and every commit in S
    of a contained request, the invariant holds (R and S agree outside C and
    private state), which is what the write guard ``hw`` and migration yield
    in one step; the caller is outside C for ``real`` and inside for ``shadow``.
``move``
    The contained set only grows between incident closures.
reads (Definition 1)
    At the end of every request, what its caller reads through view export
    (profiles, board, presence, its mail) equals what S holds.
hidden identifiers (hypotheses `hread`, `hrun` of `realizable_observably`)
    The reference execution is repeated on a copy of S in which every item
    identifier is renamed (and the request's arguments with it).  The outcome
    and the projection of the resulting state must not change: the services
    treat items of one type alike.
deceptive repair (Theorem "Deceptive repair", formal/Repair.lean)
    Every repair leaves the projection of the transaction's state unchanged
    (it touches hidden facts only), and after the repaired transaction commits
    the independent oracle finds no violated invariant in S.

verified checker (formal/Checker.lean)
    With ``TRACE`` set, every transition is also written as one line: the
    contained set before and after, the caller, the keys written in R and in
    S with their new values, and the outcomes.  ``formal/Checker.lean`` decides
    for each line whether it satisfies the guards of the model's step, with
    functions that Lean proves sound (an accepted line IS a step of the
    model).  The guards are then decided by proved code; this module only
    maps operations to keys.

Failures are collected, not raised.  ``enable_globally`` attaches a checker to
every router that runs the full mechanism.
"""

from __future__ import annotations

from collections import Counter
from typing import Any

from . import shadow as _shadow
from .observe import coalition_view
from .oracle import audit
from .sched import drive
from .shadow import ShadowRouter, scoped, v_board, v_mail, v_presence, v_profile
from .world import STORES, LedgerEntry

REGISTRY: list["Conformance"] = []
# with shared counters no checker is kept alive, so millions of short-lived routers can be checked
SHARED: Counter | None = None
SHARED_FAILURES: list[tuple] = []


TRACE = None  # a text sink for formal/Checker.lean (one transition per line)

_ACCOUNT_OPS = frozenset({"put_char", "del_char", "set_gold", "add_item", "remove_item"})
_MAIL_OPS = frozenset({"put_mail", "del_mail", "replace_mail_items"})
_LISTING_OPS = frozenset({"put_listing", "set_listing_state", "set_listing_item"})
_SEPARATORS = frozenset("|+,;=\t\n\r")
_VALUE = str.maketrans({"\t": " ", "\n": " ", "\r": " ", ";": ":"})


def _name(x) -> str:
    text = str(x)
    if _SEPARATORS & set(text):
        raise ValueError(f"name {text!r} contains a separator of the trace format")
    return text


def _value(x) -> str:
    return repr(x).translate(_VALUE)


def _stores(world) -> dict:
    return {name: getattr(world, name) for name in STORES}


class Conformance:
    def __init__(self, router: ShadowRouter, counts: Counter | None = None, failures: list | None = None):
        self.r = router
        self.counts: Counter = Counter() if counts is None else counts
        self.failures: list[tuple] = [] if failures is None else failures
        self._pending: dict[str, Any] = {}   # rid -> outcome of the reference execution
        self._depth: Counter = Counter()     # rid -> nesting of _route
        self._caller: dict[str, str] = {}
        self._seen_C: set[str] = set()
        self._closed = router.stats.get("incidents_closed", 0)
        self._orig_speculate = router._speculate
        self._orig_route = router._route
        self._orig_s_commit = router._s_commit
        self._orig_r_commit = router.R.on_commit
        router._speculate = self._speculate
        router._route = self._route
        router._s_commit = self._s_commit
        router.R.on_commit = self._r_commit
        if router.S is not None:
            router.S.on_commit = self._s_commit
        self._repaired: set = set()
        self._P: dict[str, dict] = {}        # rid -> logged execution in S awaiting its transition
        self._T: dict[str, dict] = {}        # rid -> a commit in S of a request that also runs in R
        self._r_ops: dict[str, list] = {}    # rid -> what a contained request committed in R
        self._last_spec: str | None = None
        self._lastC: list[str] | None = None
        self._t_closed = self._closed
        self._orig_adopt = router._adopt_writes
        router._adopt_writes = self._adopt_writes
        make_gate = router.make_shadow_gate

        def make():
            gate = make_gate()
            if hasattr(gate, "repair"):
                repair = gate.repair

                def checked(world, violations):
                    before = self._view(world)
                    done = repair(world, violations)
                    if done:
                        self.counts["repairs_checked"] += 1
                        if self._view(world) != before:
                            self._fail("a repair changed the projection", world.scope)
                        self._repaired.add(world.scope)
                    return done

                gate.repair = checked
            return gate

        router.make_shadow_gate = make

    # ------------------------------------------------------------------ helpers
    def _fail(self, what: str, *detail) -> None:
        self.counts["failures"] += 1
        if len(self.failures) < 20:
            self.failures.append((what, *detail))

    def _inv(self, where: str, *detail) -> None:
        diff = self.r.mirror_diff()
        self.counts["invariant_checks"] += 1
        if diff:
            self._fail("invariant broken " + where, sorted(diff)[:4], *detail)

    @staticmethod
    def _view(world) -> tuple:
        chars = sorted({c for s in world.shards.values() for c in s})
        return coalition_view(world, chars)

    def _monotone(self) -> None:
        r = self.r
        closed = r.stats.get("incidents_closed", 0)
        if closed != self._closed:
            self._closed, self._seen_C = closed, set()
        if not self._seen_C <= r.shadowed:
            self._fail("an account left C without a closure", sorted(self._seen_C - r.shadowed))
        self._seen_C = set(r.shadowed)

    # ------------------------------------------- trace for the verified checker
    def _C(self) -> list[str]:
        return sorted(_name(c) for c in self.r.shadowed)

    def _model_writes(self, world, ops) -> list[tuple[str, str]]:
        """The model keys that the operations write, with their values in `world`."""
        r = self.r
        private = getattr(r.econ_R, "is_private", lambda cid: False)
        is_account = lambda o: r.R.locate(o) is not None or (r.S is not None and r.S.locate(o) is not None)
        out: dict[str, str] = {}
        for op in ops:
            kind = op[0]
            if kind in _ACCOUNT_OPS:
                cid = op[2]
                key = ("p|a|" if private(cid) else "a|") + _name(cid)
                val = sorted((sh, chars[cid].gold, sorted(chars[cid].items))
                             for sh, chars in world.shards.items() if cid in chars)
            elif kind in _MAIL_OPS:
                m = world.mail.get(op[1])
                if kind == "replace_mail_items":
                    if m is None:
                        continue
                    owners = [m.to, m.frm]
                else:
                    owners = [op[4], op[5]]
                if any(private(o) for o in owners):
                    key = "p|m|" + _name(op[1])
                else:
                    key = "m|" + _name(op[1]) + "|" + "+".join(sorted(_name(o) for o in owners if is_account(o)))
                val = None if m is None else (m.items, m.gold)
            elif kind in _LISTING_OPS:
                listing = world.auction.get(op[1])
                if listing is None:
                    continue
                key = ("p|l|" if private(listing.seller) else "l|") + _name(op[1]) + "|" + _name(listing.seller)
                val = (listing.state, listing.price, listing.item)
            else:
                continue  # item registry and ledger: private state H
            out[key] = _value(val)
        return sorted(out.items())

    def _line(self, kind: str, a: str, C: list[str], C2: list[str], wR, wS, oR: str, oS: str) -> None:
        join = lambda w: ";".join(k + "=" + v for k, v in w)
        TRACE.write("\t".join((kind, a, ",".join(C), ",".join(C2), join(wR), join(wS), oR, oS)) + "\n")
        self.counts["transitions_logged"] += 1

    def _sync_C(self, C_pre: list[str]) -> None:
        """Accounts that moved since the last logged transition are a `move` step."""
        closed = self.r.stats.get("incidents_closed", 0)
        if closed != self._t_closed:
            self._t_closed, self._lastC = closed, None  # a closure starts a new fork
        if self._lastC is not None and self._lastC != C_pre:
            self._line("move", "", self._lastC, C_pre, [], [], "", "")

    def _adopt_writes(self, caller: str, d: int, s_ops: list[tuple]) -> None:
        r = self.r
        rid, r._adopt_rid = r._adopt_rid, None
        if rid is not None:
            # a request that ran in both worlds: from here it commits in S only (`move`, then `shadow`)
            p = self._T.pop(rid, None)
            C_pre = (p["C"] if p else self._C()) if TRACE is not None else None
            self._orig_adopt(caller, d, s_ops)
            self.counts["diverged_requests"] += 1
            self._inv("after a request left R", caller)
            if TRACE is not None:
                self._sync_C(C_pre)
                mid = sorted(set(C_pre) | {_name(caller)})
                if mid != C_pre:
                    self._line("move", "", C_pre, mid, [], [], "", "")
                self._lastC = self._C()
                if p and p["wS"]:
                    self._line("shadow", _name(caller), mid, self._lastC, [], p["wS"], "", "")
                elif self._lastC != mid:
                    self._line("move", "", mid, self._lastC, [], [], "", "")
            return
        C_pre = self._C() if TRACE is not None else None
        self._orig_adopt(caller, d, s_ops)
        if TRACE is None:
            return
        p = self._P.pop(self._last_spec, None)
        if p is None:
            self._fail("an adopted execution has no logged execution in S", caller)
            return
        self._sync_C(C_pre)
        self._lastC = self._C()
        self._line("reroute", _name(caller), C_pre, self._lastC, [], p["wS"], p["oS"], p["oS"])

    # --------------------------------------------- real / reroute: the mirror
    def _reference(self, rid: str, method: str, args: tuple) -> tuple[Any, dict]:
        r = self.r
        ref = r.S.fork()
        econ = r.economy(ref, r.flaws)
        ref.gate = r.make_shadow_gate()
        try:
            res = drive(scoped(ref, rid, getattr(econ, method)(*args)))
        except Exception:
            res = None
        self._renaming(rid, method, args, res, ref)
        return res, _stores(ref)

    def _renaming(self, rid: str, method: str, args: tuple, res: Any, ref) -> None:
        """Rename every item identifier (not order-preserving) and execute again."""
        r = self.r
        ids = set(r.S.item_type)
        f = lambda i: "~" + i[::-1]

        def ren(x):
            if isinstance(x, str):
                return f(x) if x in ids else x
            if isinstance(x, tuple):
                return tuple(ren(y) for y in x)
            if isinstance(x, list):
                return [ren(y) for y in x]
            return x

        w = r.S.fork()
        for chars in w.shards.values():
            for ch in chars.values():
                ch.items = {f(i) for i in ch.items}
        for m in w.mail.values():
            m.items = tuple(f(i) for i in m.items)
        for listing in w.auction.values():
            listing.item = f(listing.item)
        w.item_type = {f(i): t for i, t in w.item_type.items()}
        w.ledger = [LedgerEntry(e.kind, f(e.ref) if e.kind in ("mint_item", "sink_item") and e.ref in ids else e.ref,
                                e.amount, e.reason) for e in w.ledger]
        econ = r.economy(w, r.flaws)
        w.gate = r.make_shadow_gate()
        try:
            res2 = drive(scoped(w, rid, getattr(econ, method)(*ren(args))))
        except Exception:
            res2 = None
        self.counts["id_renaming_checks"] += 1
        if res2 != ren(res):
            self._fail("the outcome depends on hidden item identifiers", method, res, res2)
        if self._view(w) != self._view(ref):
            self._fail("the projection depends on hidden item identifiers", method, args)

    def _speculate(self, rid: str, method: str, args: tuple):
        ref_res, ref_state = self._reference(rid, method, args)
        res, ops = self._orig_speculate(rid, method, args)
        self.counts["executions_in_S_checked"] += 1
        if res != ref_res:
            self._fail("execution in S returns another outcome than the server", method, res, ref_res)
        if _stores(self.r.S) != ref_state:
            self._fail("execution in S is not the server's atomic execution", method, args)
        self._pending[rid] = ref_res
        if TRACE is not None:
            self._last_spec = rid
            self._P[rid] = {"wS": self._model_writes(self.r.S, ops), "oS": _value(res)}
        return res, ops

    def _r_commit(self, scope, ops) -> None:
        self._orig_r_commit(scope, ops)
        r = self.r
        if r.S is None:
            return
        if scope in r._callers and (scope in r._twins or scope in self._T):
            # a request that runs in both worlds committed in R: the model's `both` step, with
            # what its execution in S committed in this step (nothing, if it committed nothing)
            p = self._T.pop(scope, None) or {"wS": [], "a": r._callers[scope][0] if scope in r._callers else ""}
            self.counts["both_steps"] += 1
            self._inv("after a commit in both worlds", p["a"])
            if TRACE is not None:
                C = self._C()
                self._sync_C(C)
                self._lastC = C
                self._line("both", _name(p["a"]), C, C, self._model_writes(r.R, ops), p["wS"], "", "")
        elif scope in r._s_req and scope not in r._callers:
            self._r_ops[scope] = ops  # a contained request executed in R as well; kept or undone by the router
        elif scope in r._validated and scope in self._pending:
            self.counts["real_steps"] += 1
            if self._caller.get(scope) in r.shadowed:
                self._fail("a contained caller committed in R", self._caller.get(scope))
            self._inv("after a commit in R", self._caller.get(scope))
            if TRACE is not None and scope in self._P:
                C = self._C()
                self._sync_C(C)
                self._lastC = C
                self._P[scope].update(wR=self._model_writes(r.R, ops), C=C)
        else:
            self.counts["commits_in_R_outside_the_model"] += 1  # setup calls, non-atomic services (outside L1)

    # ------------------------------------------------------------------ shadow
    def _s_commit(self, scope, ops) -> None:
        C_pre = self._C() if TRACE is not None else None
        r = self.r
        if scope in r._twins:
            # a commit in S of a request that also runs in R: its transition is decided by R
            self._orig_s_commit(scope, ops)
            p = self._T.setdefault(scope, {"C": C_pre, "wS": [], "a": r._callers[scope][0] if scope in r._callers else ""})
            p["wS"] = sorted(dict(p["wS"] + self._model_writes(r.S, ops)).items())
            self._audit_repair(scope)
            return
        was_dual = scope in r._dual
        self._orig_s_commit(scope, ops)
        if r._speculating or scope not in r._s_callers:
            return
        dual = scope in r._dual and not was_dual
        r_ops = self._r_ops.pop(scope, [])
        self.counts["both_steps" if dual else "shadow_steps"] += 1
        if TRACE is not None:
            self._sync_C(C_pre)
            self._lastC = self._C()
            if dual:
                self._line("both", _name(r._s_callers[scope]), C_pre, self._lastC, self._model_writes(r.R, r_ops),
                           self._model_writes(r.S, ops), "", "")
            else:
                self._line("shadow", _name(r._s_callers[scope]), C_pre, self._lastC, [],
                           self._model_writes(r.S, ops), "", "")
        if r._s_callers[scope] not in r.shadowed:
            self._fail("a caller outside C committed in S", r._s_callers[scope])
        self._inv("after a commit in S", r._s_callers[scope])
        self._audit_repair(scope)

    def _audit_repair(self, scope) -> None:
        r = self.r
        if scope in self._repaired:
            self._repaired.discard(scope)
            self.counts["repaired_states_audited"] += 1
            bad = audit(r.S)
            if bad:
                self._fail("a repaired state violates a hidden invariant", sorted({v.kind for v in bad}))

    # ------------------------------------------------------------------- reads
    def _reads(self, caller: str) -> None:
        r = self.r
        if r.S is None or not r.export or caller in r.shadowed:
            return
        S = r.S
        self.counts["read_checks"] += 1
        accounts = sorted({c for w in (r.R, S) for chars in w.shards.values() for c in chars})
        for t in accounts:
            if v_profile(r, caller, t) != _shadow.profile(S, t):
                self._fail("exported profile differs from S", caller, t)
            if t != caller and (v_mail(r, caller, caller, t) != _shadow.mail_between(S, caller, t)
                                or v_mail(r, caller, t, caller) != _shadow.mail_between(S, t, caller)):
                self._fail("exported mail differs from S", caller, t)
        if v_board(r, caller) != tuple(sorted(_shadow.board(S))):
            self._fail("exported board differs from S", caller)
        if v_presence(r, caller) != _shadow.presence(S):
            self._fail("exported presence differs from S", caller)

    # ----------------------------------------------------------------- requests
    def _route(self, rid: str, caller: str, method: str, args: tuple):
        r = self.r
        self._caller[rid] = caller
        if caller in r.shadowed:
            self._pending.pop(rid, None)  # the request runs in S as a contained one: `shadow` steps
            self._P.pop(rid, None)        # an execution in S that was undone is no transition
        self._depth[rid] += 1
        try:
            res = yield from self._orig_route(rid, caller, method, args)
        except BaseException:
            self._depth[rid] -= 1
            if not self._depth[rid]:
                if self._P.pop(rid, None) is not None:
                    self.counts["executions_in_S_of_aborted_requests"] += 1
                self._pending.pop(rid, None)
                self._caller.pop(rid, None)
                del self._depth[rid]
            raise
        self._depth[rid] -= 1
        if self._depth[rid]:
            return res
        del self._depth[rid]
        self._caller.pop(rid, None)
        self._T.pop(rid, None)
        if TRACE is not None and rid in self._P and caller in r.shadowed and "C" not in self._P[rid]:
            self._P.pop(rid)  # the caller moved while the request was suspended: its execution in S was undone
        if TRACE is not None and rid in self._P:
            p = self._P.pop(rid)
            if "C" not in p:  # the request committed nothing in R and its execution in S wrote nothing
                p["C"], p["wR"] = self._C(), []
                self._sync_C(p["C"])
                self._lastC = p["C"]
            self._line("real", _name(caller), p["C"], p["C"], p["wR"], p["wS"], _value(res), p["oS"])
        if rid in self._pending:
            expect = self._pending.pop(rid)
            self.counts["outcomes_checked"] += 1
            if res != expect:
                self._fail("caller received another outcome than the execution in S", method, args, res, expect)
        if rid in r._twin_reply:
            expect = r._twin_reply.pop(rid)
            self.counts["outcomes_checked"] += 1
            if res != expect:
                self._fail("caller received another outcome than the execution in S", method, args, res, expect)
        if r.S is not None:
            self.counts["requests"] += 1
            self._inv("at the end of a request", caller, method)
            self._monotone()
            self._reads(caller)
        return res


def attach(router: ShadowRouter) -> Conformance:
    if SHARED is not None:
        return Conformance(router, SHARED, SHARED_FAILURES)
    c = Conformance(router)
    REGISTRY.append(c)
    return c


def eligible(router: ShadowRouter) -> bool:
    """The full mechanism of the paper on an economy without shared aggregates."""
    return bool(router.export and router.migrate and router.validating and router.migrate_hops is None
                and router.adopt and not getattr(router.econ_R, "share_aggregates", False))


def enable_globally() -> None:
    """Attach a checker to every eligible router created from now on."""
    if getattr(ShadowRouter, "_conformance_on", False):
        return
    init = ShadowRouter.__init__

    def patched(self, *a, **k):
        init(self, *a, **k)
        if eligible(self):
            attach(self)

    ShadowRouter.__init__ = patched
    ShadowRouter._conformance_on = True


def summary() -> dict:
    total: Counter = Counter()
    first = None
    for c in REGISTRY:
        total.update(c.counts)
        if first is None and c.failures:
            first = c.failures[0]
    return {"routers": len(REGISTRY), **dict(total), "failures": total.get("failures", 0), "first_failure": first}
