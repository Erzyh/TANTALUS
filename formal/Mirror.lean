/-
  TANTALUS: machine-checked mirror invariant and single-world realizability
  (Lemma "Mirror lemma" and the core of Theorem "Coalition consistency").

  Lean 4, core library only (no Mathlib).  Check with:   lean Mirror.lean

  The model is deliberately more general than the implementation:

  * keys, values, accounts, requests and outcomes are arbitrary types, so the
    results are not bounded by a number of accounts or actions;
  * what a request wrote in the real world R, and what a contained request
    wrote in the shadow world S, are ARBITRARY.  A request in R may have read
    any earlier state before a suspension point (the flawed check-then-act
    services, requests in flight at the fork); a contained request may run
    under the deceptive gate.  The proofs never look at how these writes were
    computed;
  * the set C of contained accounts at the fork is arbitrary (any flag-time
    closure), and any account may be moved into C at any time (a flag, an
    operator decision).

  What is assumed is exactly (L1) and Definitions 1-3 of the paper:

  * (L1) a routed request commits its writes in one transaction, and the
    server is deterministic: `run q s` is a function of the request (with its
    scope) and the state;
  * migration: after a commit in S every written key is owned by a contained
    account, or is private state H or an aggregate G.  A key may have several
    owners (a mail belongs to its sender and its recipient) and is contained
    as soon as one of them is.  Moving every owner of every written key, as
    Definition 2 does, is one way to satisfy this; the contained set may grow
    by any further accounts at any step;
  * validation by execution: a request of a caller outside C commits in R only
    if its execution in S at that moment writes the same thing to every key
    outside C, H and G and returns the same outcome; that execution is applied
    to S as the mirror.  Otherwise R is left unchanged, the caller moves, and
    the execution in S stands as the request's run (`Step.reroute`);
  * view export: a reader in R reads the keys of contained accounts from S.

  Results:

  * `mirror`: the invariant X ⊆ C ∪ H ∪ G holds after every run;
  * `realizable`: every labelled run of the two-world system from a fork is,
    label for label, a run of ONE server whose state is S.  Labels carry every
    read (reader, key, value) and every request (caller, request, outcome), so
    the pooled transcript of any coalition, being a projection of the labels,
    is the transcript of a single-world execution.  In that execution a
    request committed in R, and a request rolled back in R and rerouted, are
    atomic executions of the server at their commit point, and the caller
    receives exactly that execution's outcome;
  * `no_export_unrealizable`, `no_migration_unrealizable`,
    `no_validation_unrealizable`: without any one mechanism there is a run
    whose labels no single-world execution produces.

  * `realizable_observably`: the single server above keeps the repaired writes
    of contained requests.  If reads and services do not depend on hidden
    facts, and every repaired commit has the projection of a commit of the
    unrepaired server, then the accounts observe exactly what one server that
    never repairs shows them.  The second hypothesis is the deceptive-repair
    theorem, whose existence part is proved in `Repair.lean`.

  Companion files (they import this one):

  * `Repair.lean`: the deceptive-repair theorem (existence, impossibility,
    locality);
  * `Services.lean`: for a service language whose guards and replies read only
    the projection, the hypotheses of `realizable_observably` about the
    services are theorems, so nothing is assumed about them;
  * `Coupling.lean`: schedule coupling.  Requests run in segments, and under
    every schedule the router shows what one unmonitored server shows;
  * `Checker.lean`: the guards of the steps below as executable functions with
    soundness proofs.  The testbed logs every transition of the Python router
    and these functions decide whether it is a step of this model.

  Not covered: the Python and Lua code itself is not verified.  What ties it
  to this model is the proved checker run on every logged transition, an
  independent execution of each request on a copy of S (also with every item
  identifier renamed), and in the engine prototype a comparison of every
  reading with one reference server.
-/

namespace Tantalus

/-- Who a key belongs to: one or several accounts, the private state `H`, or
the aggregates `G`. -/
inductive Owner (Acct : Type) where
  | accts : List Acct → Owner Acct
  | priv : Owner Acct
  | agg : Owner Acct

/-- A key may differ between the worlds when one of its owners is a contained
account, or when it is private state or an aggregate. -/
def Owner.cov {Acct : Type} (C : Acct → Prop) : Owner Acct → Prop
  | .accts l => ∃ a, a ∈ l ∧ C a
  | .priv => True
  | .agg => True

theorem Owner.cov_mono {Acct : Type} {C C' : Acct → Prop} (h : ∀ a, C a → C' a) :
    ∀ o : Owner Acct, o.cov C → o.cov C' := by
  intro o
  cases o with
  | accts l => intro ⟨a, ha, hc⟩; exact ⟨a, ha, h a hc⟩
  | priv => intro _; trivial
  | agg => intro _; trivial

variable {Key Val Acct Req Out : Type}

/-- The write set of one transaction. -/
abbrev Writes (Key Val : Type) := Key → Option Val

/-- Apply a transaction's writes to a state. -/
def upd (w : Writes Key Val) (s : Key → Val) : Key → Val :=
  fun k => match w k with
    | some v => v
    | none => s k

/-- A deterministic server (L1): the execution of a request in a state yields
one write set and one outcome. -/
structure Server (Key Val Acct Req Out : Type) where
  owner : Key → Owner Acct
  run : Req → (Key → Val) → Writes Key Val × Out

/-- The two worlds and the set of contained accounts. -/
structure Config (Key Val Acct : Type) where
  R : Key → Val
  S : Key → Val
  C : Acct → Prop

open Classical in
/-- What a reader in R obtains for a key under view export (Definition 1):
keys of contained accounts are served from S, everything else from R. -/
noncomputable def exportView (M : Server Key Val Acct Req Out) (c : Config Key Val Acct)
    (k : Key) : Val :=
  if (M.owner k).cov c.C then c.S k else c.R k

/-- What happens in one step, as far as any account can tell (and more: the
write set of a contained request is recorded too). -/
inductive Label (Key Val Acct Req Out : Type) where
  /-- nothing observable (an account moves) -/
  | tau : Label Key Val Acct Req Out
  /-- account `v` reads key `k` and obtains `x` -/
  | read (v : Acct) (k : Key) (x : Val) : Label Key Val Acct Req Out
  /-- request `q` of caller `a` takes effect atomically with outcome `o` -/
  | atomic (a : Acct) (q : Req) (o : Out) : Label Key Val Acct Req Out
  /-- a request of `a` that ran with suspensions commits writes `w`, outcome `o` -/
  | free (a : Acct) (w : Writes Key Val) (o : Out) : Label Key Val Acct Req Out

/-- One step of the router.  The flags switch migration, validation and view
export off for the necessity results; the paper's mechanism is `Step true true true`. -/
inductive Step (mig val exp : Bool) (M : Server Key Val Acct Req Out) :
    Config Key Val Acct → Label Key Val Acct Req Out → Config Key Val Acct → Prop where
  /-- Accounts move into the shadow (a flag, a closure, an operator decision). -/
  | move {c : Config Key Val Acct} (C' : Acct → Prop) (hsub : ∀ b, c.C b → C' b) :
      Step mig val exp M c Label.tau { R := c.R, S := c.S, C := C' }
  /-- A contained caller commits arbitrary writes in S with an arbitrary
  outcome; under migration every written key is contained afterwards (Def. 2). -/
  | shadow {c : Config Key Val Acct} (a : Acct) (w : Writes Key Val) (o : Out) (C' : Acct → Prop)
      (ha : c.C a) (hsub : ∀ b, c.C b → C' b)
      (hcov : mig = true → ∀ k v, w k = some v → (M.owner k).cov C') :
      Step mig val exp M c (Label.free a w o) { R := c.R, S := upd w c.S, C := C' }
  /-- A caller outside C commits writes `wR` with outcome `oR` in R.  The
  commit is admitted only if the execution of the request in S at this moment
  writes the same to every key outside C, H and G and returns the same outcome
  (Def. 3); that execution is applied to S as the mirror. -/
  | real {c : Config Key Val Acct} (a : Acct) (q : Req) (wR : Writes Key Val) (oR : Out)
      (ha : ¬ c.C a)
      (hw : val = true → ∀ k, ¬ (M.owner k).cov c.C → wR k = (M.run q c.S).1 k)
      (ho : val = true → oR = (M.run q c.S).2) :
      Step mig val exp M c (Label.atomic a q oR)
        { R := upd wR c.R, S := upd (M.run q c.S).1 c.S, C := c.C }
  /-- A request commits in both worlds: `wS` in S and `wR` in R, with one outcome.
  The commit in R is admitted only if the two write sets agree on every key
  outside C, H and G.  This covers a request that runs in step in the two
  worlds (its writes need not be the atomic execution: a service may act on a
  value it read before a suspension) and a contained caller's request that R
  reproduces.  Nobody moves. -/
  | both {c : Config Key Val Acct} (a : Acct) (wR wS : Writes Key Val) (o : Out)
      (hw : val = true → ∀ k, ¬ (M.owner k).cov c.C → wR k = wS k) :
      Step mig val exp M c (Label.free a wS o)
        { R := upd wR c.R, S := upd wS c.S, C := c.C }
  /-- Validation failed (or the request committed nothing in R and would act
  differently in S): R is unchanged, the caller moves, and the execution in S
  stands as the request's run, with its outcome returned to the caller. -/
  | reroute {c : Config Key Val Acct} (a : Acct) (q : Req) (C' : Acct → Prop)
      (ha : ¬ c.C a) (hsub : ∀ b, c.C b → C' b) (hin : C' a)
      (hcov : mig = true → ∀ k v, (M.run q c.S).1 k = some v → (M.owner k).cov C') :
      Step mig val exp M c (Label.atomic a q (M.run q c.S).2)
        { R := c.R, S := upd (M.run q c.S).1 c.S, C := C' }
  /-- A contained account reads a key of some accounts: it reads S. -/
  | readS {c : Config Key Val Acct} (v : Acct) (k : Key) (l : List Acct)
      (hk : M.owner k = Owner.accts l) (hv : c.C v) :
      Step mig val exp M c (Label.read v k (c.S k)) c
  /-- An account outside C reads a key of some accounts: it reads R, with the
  keys of contained accounts exported from S (Def. 1). -/
  | readR {c : Config Key Val Acct} (v : Acct) (k : Key) (l : List Acct)
      (hk : M.owner k = Owner.accts l) (hv : ¬ c.C v) :
      Step mig val exp M c (Label.read v k (if exp = true then exportView M c k else c.R k)) c

/-- A labelled run of the router. -/
inductive Run (mig val exp : Bool) (M : Server Key Val Acct Req Out) :
    Config Key Val Acct → List (Label Key Val Acct Req Out) → Config Key Val Acct → Prop where
  | nil (c : Config Key Val Acct) : Run mig val exp M c [] c
  | cons {c c1 c2 : Config Key Val Acct} {l : Label Key Val Acct Req Out}
      {L : List (Label Key Val Acct Req Out)} :
      Step mig val exp M c l c1 → Run mig val exp M c1 L c2 → Run mig val exp M c (l :: L) c2

/-- The state at a fork: the worlds are equal and the contained set is arbitrary. -/
def fork (s : Key → Val) (C : Acct → Prop) : Config Key Val Acct := { R := s, S := s, C := C }

/-- The mirror invariant: outside contained accounts, private state and
aggregates the two worlds agree (`X_t ⊆ C_t ∪ H ∪ G`). -/
def Inv (M : Server Key Val Acct Req Out) (c : Config Key Val Acct) : Prop :=
  ∀ k, ¬ (M.owner k).cov c.C → c.R k = c.S k

/-- A commit in S after which every written key is contained keeps the invariant. -/
theorem shadow_commit_inv {M : Server Key Val Acct Req Out} {c : Config Key Val Acct}
    (w : Writes Key Val) (C' : Acct → Prop) (hsub : ∀ b, c.C b → C' b)
    (hcov : ∀ k v, w k = some v → (M.owner k).cov C') (hi : Inv M c) :
    Inv M { R := c.R, S := upd w c.S, C := C' } := by
  intro k hk
  have hnc : ¬ (M.owner k).cov c.C := fun h => hk (Owner.cov_mono hsub _ h)
  have hwk : w k = none := by
    cases e : w k with
    | none => rfl
    | some v => exact absurd (hcov k v e) hk
  have hS : upd w c.S k = c.S k := by simp [upd, hwk]
  show c.R k = upd w c.S k
  rw [hS]
  exact hi k hnc

theorem step_inv {exp : Bool} {M : Server Key Val Acct Req Out} {c c' : Config Key Val Acct}
    {l : Label Key Val Acct Req Out} (hs : Step true true exp M c l c') (hi : Inv M c) :
    Inv M c' := by
  cases hs with
  | move C' hsub =>
    intro k hk
    exact hi k (fun h => hk (Owner.cov_mono hsub _ h))
  | shadow a w o C' ha hsub hcov => exact shadow_commit_inv w C' hsub (hcov rfl) hi
  | real a q wR oR ha hw ho =>
    intro k hk
    have e : wR k = (M.run q c.S).1 k := hw rfl k hk
    have hR : c.R k = c.S k := hi k hk
    show upd wR c.R k = upd (M.run q c.S).1 c.S k
    simp only [upd]
    rw [e, hR]
  | both a wR wS o hw =>
    intro k hk
    have e : wR k = wS k := hw rfl k hk
    have hR : c.R k = c.S k := hi k hk
    show upd wR c.R k = upd wS c.S k
    simp only [upd]
    rw [e, hR]
  | reroute a q C' ha hsub hin hcov => exact shadow_commit_inv _ C' hsub (hcov rfl) hi
  | readS v k l hk hv => exact hi
  | readR v k l hk hv => exact hi

theorem run_inv {exp : Bool} {M : Server Key Val Acct Req Out} {c c' : Config Key Val Acct}
    {L : List (Label Key Val Acct Req Out)} (h : Run true true exp M c L c') :
    Inv M c → Inv M c' := by
  induction h with
  | nil c => exact id
  | cons hs _ ih => exact fun hi => ih (step_inv hs hi)

/-- **Mirror lemma.**  Under copy-on-write migration and commit-time
validation, the invariant holds after every run from a fork, whatever the
flag-time closure, the schedule, and the writes of contained or suspended
requests. -/
theorem mirror {exp : Bool} {M : Server Key Val Acct Req Out} {s : Key → Val} {C : Acct → Prop}
    {c : Config Key Val Acct} {L : List (Label Key Val Acct Req Out)}
    (h : Run true true exp M (fork s C) L c) : Inv M c :=
  run_inv h (fun _ _ => rfl)

/-- With export, a reader in R reads every key exactly as it is in S. -/
theorem exportView_eq {M : Server Key Val Acct Req Out} {c : Config Key Val Acct}
    (hi : Inv M c) (k : Key) : exportView M c k = c.S k := by
  unfold exportView
  split
  · rfl
  · next hk => exact hi k hk

/-- The contained set only grows. -/
theorem step_mono {mig val exp : Bool} {M : Server Key Val Acct Req Out}
    {c c' : Config Key Val Acct} {l : Label Key Val Acct Req Out}
    (hs : Step mig val exp M c l c') : ∀ a, c.C a → c'.C a := by
  cases hs with
  | move C' hsub => exact hsub
  | shadow a w o C' ha hsub hcov => exact hsub
  | real a q wR oR ha hw ho => intro b hb; exact hb
  | both a wR wS o hw => intro b hb; exact hb
  | reroute a q C' ha hsub hin hcov => exact hsub
  | readS v k l hk hv => intro b hb; exact hb
  | readR v k l hk hv => intro b hb; exact hb

/-! ### Single-world realizability -/

/-- One step of ONE server with a single state.  A read returns the state, an
atomic request is the server's execution on the current state, and a request
that ran with suspensions commits some writes. -/
inductive SStep (M : Server Key Val Acct Req Out) :
    (Key → Val) → Label Key Val Acct Req Out → (Key → Val) → Prop where
  | tau (s : Key → Val) : SStep M s Label.tau s
  | read (v : Acct) (k : Key) (s : Key → Val) : SStep M s (Label.read v k (s k)) s
  | atomic (a : Acct) (q : Req) (s : Key → Val) :
      SStep M s (Label.atomic a q (M.run q s).2) (upd (M.run q s).1 s)
  | free (a : Acct) (w : Writes Key Val) (o : Out) (s : Key → Val) :
      SStep M s (Label.free a w o) (upd w s)

/-- A labelled run of the single server. -/
inductive SRun (M : Server Key Val Acct Req Out) :
    (Key → Val) → List (Label Key Val Acct Req Out) → (Key → Val) → Prop where
  | nil (s : Key → Val) : SRun M s [] s
  | cons {s s1 s2 : Key → Val} {l : Label Key Val Acct Req Out}
      {L : List (Label Key Val Acct Req Out)} :
      SStep M s l s1 → SRun M s1 L s2 → SRun M s (l :: L) s2

/-- Each step of the router is, with the same label, a step of the single
server from S to S.  The read case is where the mirror invariant is used. -/
theorem step_sim {M : Server Key Val Acct Req Out} {c c' : Config Key Val Acct}
    {l : Label Key Val Acct Req Out} (hs : Step true true true M c l c') (hi : Inv M c) :
    SStep M c.S l c'.S := by
  cases hs with
  | move C' hsub => exact SStep.tau c.S
  | shadow a w o C' ha hsub hcov => exact SStep.free a w o c.S
  | real a q wR oR ha hw ho =>
    have e : oR = (M.run q c.S).2 := ho rfl
    subst e
    exact SStep.atomic a q c.S
  | both a wR wS o hw => exact SStep.free a wS o c.S
  | reroute a q C' ha hsub hin hcov => exact SStep.atomic a q c.S
  | readS v k l hk hv => exact SStep.read v k c.S
  | readR v k l hk hv =>
    have e : (if true = true then exportView M c k else c.R k) = exportView M c k := by simp
    rw [e, exportView_eq hi k]
    exact SStep.read v k c.S

theorem run_sim {M : Server Key Val Acct Req Out} {c c' : Config Key Val Acct}
    {L : List (Label Key Val Acct Req Out)} (h : Run true true true M c L c') :
    Inv M c → SRun M c.S L c'.S := by
  induction h with
  | nil c => exact fun _ => SRun.nil c.S
  | cons hs _ ih => exact fun hi => SRun.cons (step_sim hs hi) (ih (step_inv hs hi))

/-- **Single-world realizability.**  Every run of the router from a fork is,
label for label, a run of one server that starts in the fork state and whose
state is S: every reader reads that server's state, and every request
committed in R or rerouted is that server's atomic execution, with the outcome
its caller received. -/
theorem realizable {M : Server Key Val Acct Req Out} {s : Key → Val} {C : Acct → Prop}
    {c : Config Key Val Acct} {L : List (Label Key Val Acct Req Out)}
    (h : Run true true true M (fork s C) L c) : SRun M s L c.S :=
  run_sim h (fun _ _ => rfl)

/-! ### Necessity: without any one mechanism some run is not realizable

Two accounts (`true` is contained, `false` is honest), one key per account,
natural-number values, and a server whose requests write nothing. -/

theorem SRun.cons_inv {M : Server Key Val Acct Req Out} {s s2 : Key → Val}
    {l : Label Key Val Acct Req Out} {L : List (Label Key Val Acct Req Out)}
    (h : SRun M s (l :: L) s2) : ∃ s1, SStep M s l s1 ∧ SRun M s1 L s2 := by
  cases h with
  | cons h1 h2 => exact ⟨_, h1, h2⟩

theorem SStep.read_inv {M : Server Key Val Acct Req Out} {s s' : Key → Val}
    {v : Acct} {k : Key} {x : Val} (h : SStep M s (Label.read v k x) s') :
    x = s k ∧ s' = s := by
  cases h with
  | read => exact ⟨rfl, rfl⟩

theorem SStep.free_inv {M : Server Key Val Acct Req Out} {s s' : Key → Val}
    {a : Acct} {w : Writes Key Val} {o : Out} (h : SStep M s (Label.free a w o) s') :
    s' = upd w s := by
  cases h with
  | free => rfl

theorem SStep.atomic_inv {M : Server Key Val Acct Req Out} {s s' : Key → Val}
    {a : Acct} {q : Req} {o : Out} (h : SStep M s (Label.atomic a q o) s') :
    s' = upd (M.run q s).1 s := by
  cases h with
  | atomic => rfl

/-- The example server. -/
def ex : Server Bool Nat Bool Unit Unit where
  owner := fun k => Owner.accts [k]
  run := fun _ _ => (fun _ => none, ())

/-- A transaction that writes 1 to the key of account `b`. -/
def w1 (b : Bool) : Writes Bool Nat := fun k => if k = b then some 1 else none

/-- The fork of the examples: every key is 0 and account `true` is contained. -/
def c0 : Config Bool Nat Bool := fork (fun _ => 0) (fun b => b = true)

/-- Without view export: the contained account writes its own key in S, and
an honest reader in R still reads the old value. -/
theorem no_export_unrealizable :
    ∃ (L : List (Label Bool Nat Bool Unit Unit)) (c : Config Bool Nat Bool),
      Run true true false ex c0 L c ∧ ¬ ∃ s', SRun ex c0.S L s' := by
  refine ⟨_, _, Run.cons (Step.shadow true (w1 true) () (fun b => b = true) rfl (fun _ hb => hb)
      (by intro _ k v hkv; simp [w1] at hkv; exact ⟨k, by simp, hkv.1⟩))
    (Run.cons (Step.readR false true [true] rfl (by simp)) (Run.nil _)), ?_⟩
  intro ⟨s', h⟩
  obtain ⟨s1, h1, h⟩ := h.cons_inv
  obtain ⟨s2, h2, _⟩ := h.cons_inv
  have e1 := h1.free_inv
  have e2 := h2.read_inv.1
  subst e1
  simp [upd, w1, c0, fork] at e2

/-- Without migration: the contained account writes the key of an honest
account, which stays in R and reads its own key there. -/
theorem no_migration_unrealizable :
    ∃ (L : List (Label Bool Nat Bool Unit Unit)) (c : Config Bool Nat Bool),
      Run false true true ex c0 L c ∧ ¬ ∃ s', SRun ex c0.S L s' := by
  refine ⟨_, _, Run.cons (Step.shadow true (w1 false) () (fun b => b = true) rfl (fun _ hb => hb)
      (by intro h; cases h))
    (Run.cons (Step.readR false false [false] rfl (by simp)) (Run.nil _)), ?_⟩
  intro ⟨s', h⟩
  obtain ⟨s1, h1, h⟩ := h.cons_inv
  obtain ⟨s2, h2, _⟩ := h.cons_inv
  have e1 := h1.free_inv
  have e2 := h2.read_inv.1
  subst e1
  simp [exportView, Owner.cov, ex, upd, w1, c0, fork] at e2

/-- Without validation: an honest caller commits in R a write that the
server's execution does not make, and then reads it. -/
theorem no_validation_unrealizable :
    ∃ (L : List (Label Bool Nat Bool Unit Unit)) (c : Config Bool Nat Bool),
      Run true false true ex c0 L c ∧ ¬ ∃ s', SRun ex c0.S L s' := by
  refine ⟨_, _, Run.cons (Step.real false () (w1 false) () (by simp [c0, fork]) (by simp) (by simp))
    (Run.cons (Step.readR false false [false] rfl (by simp [c0, fork])) (Run.nil _)), ?_⟩
  intro ⟨s', h⟩
  obtain ⟨s1, h1, h⟩ := h.cons_inv
  obtain ⟨s2, h2, _⟩ := h.cons_inv
  have e1 := h1.atomic_inv
  have e2 := h2.read_inv.1
  subst e1
  simp [exportView, Owner.cov, ex, upd, w1, c0, fork] at e2

/-! ### Hidden facts: realizability by the server that admits the exploit

`realizable` keeps the writes of contained requests as they were in S, where
the deceptive gate has repaired them.  The reference server of the paper does
not repair: it admits the exploit's own writes.  The two differ only in facts
that no account reads.  This section makes the remaining assumptions explicit
and proves that they suffice:

* `sim s t`: the states `s` and `t` have the same projection;
* reads and requests do not depend on hidden facts (`hread`, `hrun`: the
  services treat items of one type alike);
* every commit of a contained request in S satisfies `ok`, and an `ok` commit
  has the same projection as some commit of the unrepaired server (`hrep`;
  this is what the deceptive-repair theorem provides, see `Repair` below).

Then what the accounts observe in a run of the router is what they observe in
a run of one server that never repairs. -/

/-- The observable part of a label: read values through `ob`, and for a
contained request its caller and outcome but not its (hidden) write set. -/
inductive VLabel (Key Obs Acct Req Out : Type) where
  | tau : VLabel Key Obs Acct Req Out
  | read (v : Acct) (k : Key) (x : Obs) : VLabel Key Obs Acct Req Out
  | atomic (a : Acct) (q : Req) (o : Out) : VLabel Key Obs Acct Req Out
  | free (a : Acct) (o : Out) : VLabel Key Obs Acct Req Out

def Label.vis {Obs : Type} (ob : Key → Val → Obs) :
    Label Key Val Acct Req Out → VLabel Key Obs Acct Req Out
  | Label.tau => VLabel.tau
  | Label.read v k x => VLabel.read v k (ob k x)
  | Label.atomic a q o => VLabel.atomic a q o
  | Label.free a _ o => VLabel.free a o

/-- A run of the router in which every commit of a contained request satisfies `ok`. -/
inductive RunP (M : Server Key Val Acct Req Out) (ok : (Key → Val) → Writes Key Val → Prop) :
    Config Key Val Acct → List (Label Key Val Acct Req Out) → Config Key Val Acct → Prop where
  | nil (c : Config Key Val Acct) : RunP M ok c [] c
  | cons {c c1 c2 : Config Key Val Acct} {l : Label Key Val Acct Req Out}
      {L : List (Label Key Val Acct Req Out)} :
      Step true true true M c l c1 → (∀ a w o, l = Label.free a w o → ok c.S w) →
      RunP M ok c1 L c2 → RunP M ok c (l :: L) c2

/-- A run of the single server in which every free commit satisfies `ok`. -/
inductive SRunP (M : Server Key Val Acct Req Out) (ok : (Key → Val) → Writes Key Val → Prop) :
    (Key → Val) → List (Label Key Val Acct Req Out) → (Key → Val) → Prop where
  | nil (s : Key → Val) : SRunP M ok s [] s
  | cons {s s1 s2 : Key → Val} {l : Label Key Val Acct Req Out}
      {L : List (Label Key Val Acct Req Out)} :
      SStep M s l s1 → (∀ a w o, l = Label.free a w o → ok s w) →
      SRunP M ok s1 L s2 → SRunP M ok s (l :: L) s2

theorem runP_sim {M : Server Key Val Acct Req Out} {ok : (Key → Val) → Writes Key Val → Prop}
    {c c' : Config Key Val Acct} {L : List (Label Key Val Acct Req Out)}
    (h : RunP M ok c L c') : Inv M c → SRunP M ok c.S L c'.S := by
  induction h with
  | nil c => exact fun _ => SRunP.nil c.S
  | cons hs hok _ ih => exact fun hi => SRunP.cons (step_sim hs hi) hok (ih (step_inv hs hi))

/-- One step transfers across states with the same projection. -/
theorem sstep_transfer {Obs : Type} {M : Server Key Val Acct Req Out}
    {ok : (Key → Val) → Writes Key Val → Prop} {sim : (Key → Val) → (Key → Val) → Prop}
    {ob : Key → Val → Obs}
    (hread : ∀ s t k, sim s t → ob k (s k) = ob k (t k))
    (hrun : ∀ q s t, sim s t →
      (M.run q s).2 = (M.run q t).2 ∧ sim (upd (M.run q s).1 s) (upd (M.run q t).1 t))
    (hrep : ∀ s t w, ok s w → sim s t → ∃ w', sim (upd w s) (upd w' t))
    {s s1 t : Key → Val} {l : Label Key Val Acct Req Out}
    (hs : SStep M s l s1) (hok : ∀ a w o, l = Label.free a w o → ok s w) (hst : sim s t) :
    ∃ l' t1, SStep M t l' t1 ∧ l'.vis ob = l.vis ob ∧ sim s1 t1 := by
  cases hs with
  | tau => exact ⟨Label.tau, t, SStep.tau t, rfl, hst⟩
  | read v k =>
    refine ⟨Label.read v k (t k), t, SStep.read v k t, ?_, hst⟩
    show VLabel.read v k (ob k (t k)) = VLabel.read v k (ob k (s k))
    rw [hread s t k hst]
  | atomic a q =>
    refine ⟨Label.atomic a q (M.run q t).2, _, SStep.atomic a q t, ?_, (hrun q s t hst).2⟩
    show VLabel.atomic a q (M.run q t).2 = VLabel.atomic a q (M.run q s).2
    rw [(hrun q s t hst).1]
  | free a w o =>
    obtain ⟨w', hw'⟩ := hrep s t w (hok a w o rfl) hst
    exact ⟨Label.free a w' o, _, SStep.free a w' o t, rfl, hw'⟩

theorem srun_transfer {Obs : Type} {M : Server Key Val Acct Req Out}
    {ok : (Key → Val) → Writes Key Val → Prop} {sim : (Key → Val) → (Key → Val) → Prop}
    {ob : Key → Val → Obs}
    (hread : ∀ s t k, sim s t → ob k (s k) = ob k (t k))
    (hrun : ∀ q s t, sim s t →
      (M.run q s).2 = (M.run q t).2 ∧ sim (upd (M.run q s).1 s) (upd (M.run q t).1 t))
    (hrep : ∀ s t w, ok s w → sim s t → ∃ w', sim (upd w s) (upd w' t))
    {s s' : Key → Val} {L : List (Label Key Val Acct Req Out)}
    (h : SRunP M ok s L s') :
    ∀ t, sim s t → ∃ L' t', SRun M t L' t' ∧ L'.map (Label.vis ob) = L.map (Label.vis ob) ∧ sim s' t' := by
  induction h with
  | nil s => exact fun t hst => ⟨[], t, SRun.nil t, rfl, hst⟩
  | cons hs hok _ ih =>
    intro t hst
    obtain ⟨l', t1, h1, e1, hs1⟩ := sstep_transfer hread hrun hrep hs hok hst
    obtain ⟨L', t', h2, e2, hs2⟩ := ih t1 hs1
    refine ⟨l' :: L', t', SRun.cons h1 h2, ?_, hs2⟩
    simp [List.map, e1, e2]

/-- **Observable realizability.**  If reads and services do not depend on
hidden facts and every repaired commit has the projection of a commit of the
unrepaired server, then every run of the router from a fork shows the accounts
exactly what some run of ONE unrepaired server shows them. -/
theorem realizable_observably {Obs : Type} {M : Server Key Val Acct Req Out}
    {ok : (Key → Val) → Writes Key Val → Prop} {sim : (Key → Val) → (Key → Val) → Prop}
    {ob : Key → Val → Obs}
    (hrefl : ∀ s, sim s s)
    (hread : ∀ s t k, sim s t → ob k (s k) = ob k (t k))
    (hrun : ∀ q s t, sim s t →
      (M.run q s).2 = (M.run q t).2 ∧ sim (upd (M.run q s).1 s) (upd (M.run q t).1 t))
    (hrep : ∀ s t w, ok s w → sim s t → ∃ w', sim (upd w s) (upd w' t))
    {s : Key → Val} {C : Acct → Prop} {c : Config Key Val Acct}
    {L : List (Label Key Val Acct Req Out)} (h : RunP M ok (fork s C) L c) :
    ∃ L' t', SRun M s L' t' ∧ L'.map (Label.vis ob) = L.map (Label.vis ob) ∧ sim c.S t' :=
  srun_transfer hread hrun hrep (runP_sim h (fun _ _ => rfl)) s (hrefl s)

end Tantalus

#print axioms Tantalus.mirror
#print axioms Tantalus.realizable
#print axioms Tantalus.no_export_unrealizable
#print axioms Tantalus.no_migration_unrealizable
#print axioms Tantalus.no_validation_unrealizable
#print axioms Tantalus.realizable_observably
