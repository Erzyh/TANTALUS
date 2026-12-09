/-
  TANTALUS: machine-checked schedule coupling (Proposition "Schedule coupling").

  Lean 4, core library only.  Check with:   lean Coupling.lean
  (after `lean -o Mirror.olean Mirror.lean`, with LEAN_PATH=.)

  `Mirror.lean` treats the writes of a request that ran with suspensions as
  arbitrary, which is enough for realizability under SOME schedule.  This file
  fixes the schedule.  A request is a program that runs in segments: when it
  is resumed it reads the current state, commits some writes and either
  suspends again or returns its outcome.  A schedule is a list of events:
  a request starts, a request in flight is resumed, an account reads a key.

  Two systems run the same schedule from the same state:

  * the null world: one unmonitored server (`nrun`), a function of the schedule;
  * the router (`LRun`).  Lockstep execution (Def. 2): every segment runs on S
    at the point where the schedule resumes it.  Its writes in S may be
    replaced by a deceptive repair, which has the same projection (`sim`).
    What the segment commits in R is ARBITRARY, subject to dual-world
    comparison and migration (Def. 3): outside the contained accounts, H and G
    the two write sets agree, where the contained set may have grown in this
    step.  This one rule covers a commit in both worlds, a commit in S only
    with the migration of every owner of a written key, and a rerouted
    request.  Readers in R read through view export (Def. 1).

  Assumptions, as in the proposition:

  * reads do not depend on hidden facts (`hread`);
  * a service run on two states with the same projection commits writes with
    the same projection, returns the same outcome and continues alike
    (`PRel`): services treat items of one type alike, and a honeytoken merges
    like the identifier it stands for.  `Services.lean` proves the
    one-segment case for a service language;
  * `sim` is transitive.

  Result:

  * `coupling`: under every schedule, the labels of the router's run (every
    read with the value observed, every outcome with its caller) are exactly
    the labels of the null world under the same schedule, and the projection
    of S stays that of the null world.  Hence the transcript of every
    coalition is the same in the two worlds.
  * `coupling_fork`: the same from a fork with any contained set.
-/

import Mirror

set_option linter.deprecated false

namespace Tantalus

variable {Key Val Acct Out Obs Rid Q : Type}

/-- A request in flight.  Resumed in a state, it commits writes and continues. -/
inductive Prog (Key Val Out : Type) where
  | ret : Out → Prog Key Val Out
  | seg : ((Key → Val) → Writes Key Val × Prog Key Val Out) → Prog Key Val Out

/-- Two programs act alike on states with the same projection: the states stay
alike after every segment, and the outcomes are equal. -/
inductive PRel (sim : (Key → Val) → (Key → Val) → Prop) :
    Prog Key Val Out → Prog Key Val Out → Prop where
  | ret (o : Out) : PRel sim (Prog.ret o) (Prog.ret o)
  | seg (f g : (Key → Val) → Writes Key Val × Prog Key Val Out)
      (hw : ∀ s t, sim s t → sim (upd (f s).1 s) (upd (g t).1 t))
      (hk : ∀ s t, sim s t → PRel sim (f s).2 (g t).2) :
      PRel sim (Prog.seg f) (Prog.seg g)

/-- One event of a schedule. -/
inductive Event (Key Acct Rid Q : Type) where
  | start (r : Rid) (a : Acct) (q : Q) : Event Key Acct Rid Q
  | resume (r : Rid) : Event Key Acct Rid Q
  | read (v : Acct) (k : Key) : Event Key Acct Rid Q

/-- What the accounts observe in one step. -/
inductive CLabel (Key Obs Acct Out : Type) where
  | tau : CLabel Key Obs Acct Out
  | read (v : Acct) (k : Key) (x : Obs) : CLabel Key Obs Acct Out
  | out (a : Acct) (o : Out) : CLabel Key Obs Acct Out

/-- The requests in flight. -/
abbrev Pool (Key Val Acct Out Rid : Type) := Rid → Option (Acct × Prog Key Val Out)

def Pool.set [DecidableEq Rid] (P : Pool Key Val Acct Out Rid) (r : Rid)
    (x : Option (Acct × Prog Key Val Out)) : Pool Key Val Acct Out Rid :=
  fun r' => if r' = r then x else P r'

/-! ### The null world: one unmonitored server under a schedule -/

def nstep [DecidableEq Rid] (prog : Q → Prog Key Val Out) (ob : Key → Val → Obs)
    (e : Event Key Acct Rid Q) (n : Key → Val) (P : Pool Key Val Acct Out Rid) :
    CLabel Key Obs Acct Out × (Key → Val) × Pool Key Val Acct Out Rid :=
  match e with
  | Event.start r a q => (CLabel.tau, n, P.set r (some (a, prog q)))
  | Event.read v k => (CLabel.read v k (ob k (n k)), n, P)
  | Event.resume r =>
    match P r with
    | none => (CLabel.tau, n, P)
    | some (a, Prog.ret o) => (CLabel.out a o, n, P.set r none)
    | some (a, Prog.seg f) => (CLabel.tau, upd (f n).1 n, P.set r (some (a, (f n).2)))

def nrun [DecidableEq Rid] (prog : Q → Prog Key Val Out) (ob : Key → Val → Obs) :
    List (Event Key Acct Rid Q) → (Key → Val) → Pool Key Val Acct Out Rid →
    List (CLabel Key Obs Acct Out)
  | [], _, _ => []
  | e :: es, n, P =>
    (nstep prog ob e n P).1 :: nrun prog ob es (nstep prog ob e n P).2.1 (nstep prog ob e n P).2.2

/-! ### The router under the same schedule -/

/-- One step of the router on one event of the schedule. -/
inductive LStep [DecidableEq Rid] (owner : Key → Owner Acct) (prog : Q → Prog Key Val Out)
    (ob : Key → Val → Obs) (sim : (Key → Val) → (Key → Val) → Prop) :
    Event Key Acct Rid Q → Config Key Val Acct → Pool Key Val Acct Out Rid →
    CLabel Key Obs Acct Out → Config Key Val Acct → Pool Key Val Acct Out Rid → Prop where
  /-- A request starts in both worlds; accounts may move (a flag, an operator). -/
  | start {c : Config Key Val Acct} {P : Pool Key Val Acct Out Rid} (r : Rid) (a : Acct) (q : Q)
      (C' : Acct → Prop) (hsub : ∀ b, c.C b → C' b) :
      LStep owner prog ob sim (Event.start r a q) c P CLabel.tau
        { R := c.R, S := c.S, C := C' } (P.set r (some (a, prog q)))
  /-- Nothing is in flight under this identifier. -/
  | idle {c : Config Key Val Acct} {P : Pool Key Val Acct Out Rid} (r : Rid) (h : P r = none) :
      LStep owner prog ob sim (Event.resume r) c P CLabel.tau c P
  /-- The request returns: the caller receives the outcome of its run in S. -/
  | done {c : Config Key Val Acct} {P : Pool Key Val Acct Out Rid} (r : Rid) (a : Acct) (o : Out)
      (h : P r = some (a, Prog.ret o)) :
      LStep owner prog ob sim (Event.resume r) c P (CLabel.out a o) c (P.set r none)
  /-- Lockstep execution and dual-world comparison: the segment runs on S now.
  S commits `wS`, the segment's writes or a repair with the same projection.
  R commits `wR`, which agrees with `wS` outside the contained accounts, H
  and G after the accounts in `C'` have moved. -/
  | seg {c : Config Key Val Acct} {P : Pool Key Val Acct Out Rid} (r : Rid) (a : Acct)
      (f : (Key → Val) → Writes Key Val × Prog Key Val Out) (wR wS : Writes Key Val)
      (C' : Acct → Prop) (h : P r = some (a, Prog.seg f)) (hsub : ∀ b, c.C b → C' b)
      (hrep : sim (upd wS c.S) (upd (f c.S).1 c.S))
      (hw : ∀ k, ¬ (owner k).cov C' → wR k = wS k) :
      LStep owner prog ob sim (Event.resume r) c P CLabel.tau
        { R := upd wR c.R, S := upd wS c.S, C := C' } (P.set r (some (a, (f c.S).2)))
  /-- A contained account reads S. -/
  | readS {c : Config Key Val Acct} {P : Pool Key Val Acct Out Rid} (v : Acct) (k : Key)
      (hv : c.C v) :
      LStep owner prog ob sim (Event.read v k) c P (CLabel.read v k (ob k (c.S k))) c P
  /-- An account outside C reads R through view export (Def. 1). -/
  | readR {c : Config Key Val Acct} {P : Pool Key Val Acct Out Rid} (v : Acct) (k : Key)
      (x : Val) (hv : ¬ c.C v)
      (hx : ((owner k).cov c.C → x = c.S k) ∧ (¬ (owner k).cov c.C → x = c.R k)) :
      LStep owner prog ob sim (Event.read v k) c P (CLabel.read v k (ob k x)) c P

/-- A run of the router under a schedule. -/
inductive LRun [DecidableEq Rid] (owner : Key → Owner Acct) (prog : Q → Prog Key Val Out)
    (ob : Key → Val → Obs) (sim : (Key → Val) → (Key → Val) → Prop) :
    List (Event Key Acct Rid Q) → Config Key Val Acct → Pool Key Val Acct Out Rid →
    List (CLabel Key Obs Acct Out) → Prop where
  | nil (c : Config Key Val Acct) (P : Pool Key Val Acct Out Rid) :
      LRun owner prog ob sim [] c P []
  | cons {e : Event Key Acct Rid Q} {es : List (Event Key Acct Rid Q)}
      {c c1 : Config Key Val Acct} {P P1 : Pool Key Val Acct Out Rid}
      {l : CLabel Key Obs Acct Out} {L : List (CLabel Key Obs Acct Out)} :
      LStep owner prog ob sim e c P l c1 P1 → LRun owner prog ob sim es c1 P1 L →
      LRun owner prog ob sim (e :: es) c P (l :: L)

/-- The mirror invariant with the owner map alone. -/
def InvO (owner : Key → Owner Acct) (c : Config Key Val Acct) : Prop :=
  ∀ k, ¬ (owner k).cov c.C → c.R k = c.S k

/-- The pools of the two systems hold the same callers and programs that act alike. -/
def PoolRel (sim : (Key → Val) → (Key → Val) → Prop) (P P' : Pool Key Val Acct Out Rid) : Prop :=
  ∀ r, (P r = none ∧ P' r = none) ∨
    ∃ a p p', P r = some (a, p) ∧ P' r = some (a, p') ∧ PRel sim p p'

theorem PoolRel.set [DecidableEq Rid] {sim : (Key → Val) → (Key → Val) → Prop}
    {P P' : Pool Key Val Acct Out Rid} (h : PoolRel sim P P') (r : Rid)
    {x x' : Option (Acct × Prog Key Val Out)}
    (hx : (x = none ∧ x' = none) ∨ ∃ a p p', x = some (a, p) ∧ x' = some (a, p') ∧ PRel sim p p') :
    PoolRel sim (Pool.set P r x) (Pool.set P' r x') := by
  intro r'
  unfold Pool.set
  by_cases e : r' = r
  · rw [if_pos e, if_pos e]; exact hx
  · rw [if_neg e, if_neg e]; exact h r'

/-- One step: the router and the null world emit the same label and stay alike. -/
theorem lstep_coupled [DecidableEq Rid] {owner : Key → Owner Acct} {prog : Q → Prog Key Val Out}
    {ob : Key → Val → Obs} {sim : (Key → Val) → (Key → Val) → Prop}
    (htrans : ∀ s t u, sim s t → sim t u → sim s u)
    (hread : ∀ s t k, sim s t → ob k (s k) = ob k (t k))
    (hprog : ∀ q, PRel sim (prog q) (prog q))
    {e : Event Key Acct Rid Q} {c c1 : Config Key Val Acct} {P P1 P' : Pool Key Val Acct Out Rid}
    {l : CLabel Key Obs Acct Out} {n : Key → Val}
    (hs : LStep owner prog ob sim e c P l c1 P1)
    (hi : InvO owner c) (hsim : sim c.S n) (hp : PoolRel sim P P') :
    (nstep prog ob e n P').1 = l ∧ InvO owner c1 ∧ sim c1.S (nstep prog ob e n P').2.1 ∧
      PoolRel sim P1 (nstep prog ob e n P').2.2 := by
  cases hs with
  | start r a q C' hsub =>
    refine ⟨rfl, ?_, hsim, ?_⟩
    · intro k hk
      exact hi k (fun h => hk (Owner.cov_mono hsub _ h))
    · exact hp.set r (Or.inr ⟨a, _, _, rfl, rfl, hprog q⟩)
  | idle r h =>
    have h' : P' r = none := by
      cases hp r with
      | inl x => exact x.2
      | inr x => obtain ⟨a, p, p', e1, _, _⟩ := x; rw [h] at e1; cases e1
    simp [nstep, h']
    exact ⟨hi, hsim, hp⟩
  | done r a o h =>
    cases hp r with
    | inl x => rw [h] at x; cases x.1
    | inr x =>
      obtain ⟨a', p, p', e1, e2, hrel⟩ := x
      rw [h] at e1
      cases e1
      cases hrel
      simp [nstep, e2]
      exact ⟨hi, hsim, hp.set r (Or.inl ⟨rfl, rfl⟩)⟩
  | seg r a f wR wS C' h hsub hrep hw =>
    cases hp r with
    | inl x => rw [h] at x; cases x.1
    | inr x =>
      obtain ⟨a', p, p', e1, e2, hrel⟩ := x
      rw [h] at e1
      cases e1
      cases hrel with
      | seg _ g hfw hfk =>
        have hstep := And.intro (hfw c.S n hsim) (hfk c.S n hsim)
        simp [nstep, e2]
        refine ⟨?_, htrans _ _ _ hrep hstep.1, hp.set r (Or.inr ⟨a, _, _, rfl, rfl, hstep.2⟩)⟩
        intro k hk
        have hnc : ¬ (owner k).cov c.C := fun hc => hk (Owner.cov_mono hsub _ hc)
        have e : wR k = wS k := hw k hk
        have hR : c.R k = c.S k := hi k hnc
        show upd wR c.R k = upd wS c.S k
        simp only [upd]
        rw [e, hR]
  | readS v k hv =>
    refine ⟨?_, hi, hsim, hp⟩
    show CLabel.read v k (ob k (n k)) = CLabel.read v k (ob k (c.S k))
    rw [hread c.S n k hsim]
  | readR v k x hv hx =>
    refine ⟨?_, hi, hsim, hp⟩
    have ex : x = c.S k := by
      by_cases hc : (owner k).cov c.C
      · exact hx.1 hc
      · rw [hx.2 hc]; exact hi k hc
    show CLabel.read v k (ob k (n k)) = CLabel.read v k (ob k x)
    rw [ex, hread c.S n k hsim]

/-- **Schedule coupling.**  Under every schedule the router's run shows every
account what the unmonitored server shows under the same schedule. -/
theorem coupling [DecidableEq Rid] {owner : Key → Owner Acct} {prog : Q → Prog Key Val Out}
    {ob : Key → Val → Obs} {sim : (Key → Val) → (Key → Val) → Prop}
    (htrans : ∀ s t u, sim s t → sim t u → sim s u)
    (hread : ∀ s t k, sim s t → ob k (s k) = ob k (t k))
    (hprog : ∀ q, PRel sim (prog q) (prog q))
    {es : List (Event Key Acct Rid Q)} {c : Config Key Val Acct} {P : Pool Key Val Acct Out Rid}
    {L : List (CLabel Key Obs Acct Out)}
    (h : LRun owner prog ob sim es c P L) :
    ∀ (n : Key → Val) (P' : Pool Key Val Acct Out Rid),
      InvO owner c → sim c.S n → PoolRel sim P P' → nrun prog ob es n P' = L := by
  induction h with
  | nil c P => intro n P' _ _ _; rfl
  | cons hs _ ih =>
    intro n P' hi hsim hp
    obtain ⟨e1, hi1, hsim1, hp1⟩ := lstep_coupled htrans hread hprog hs hi hsim hp
    show (nstep prog ob _ n P').1 :: nrun prog ob _ _ _ = _
    rw [e1, ih _ _ hi1 hsim1 hp1]

/-- Schedule coupling from a fork: any contained set, no request in flight. -/
theorem coupling_fork [DecidableEq Rid] {owner : Key → Owner Acct} {prog : Q → Prog Key Val Out}
    {ob : Key → Val → Obs} {sim : (Key → Val) → (Key → Val) → Prop}
    (hrefl : ∀ s, sim s s)
    (htrans : ∀ s t u, sim s t → sim t u → sim s u)
    (hread : ∀ s t k, sim s t → ob k (s k) = ob k (t k))
    (hprog : ∀ q, PRel sim (prog q) (prog q))
    {es : List (Event Key Acct Rid Q)} {s : Key → Val} {C : Acct → Prop}
    {L : List (CLabel Key Obs Acct Out)}
    (h : LRun owner prog ob sim es (fork s C) (fun _ => none) L) :
    nrun prog ob es s (fun _ => none) = L :=
  coupling htrans hread hprog h s (fun _ => none) (fun _ _ => rfl) (hrefl s)
    (fun _ => Or.inl ⟨rfl, rfl⟩)

end Tantalus

#print axioms Tantalus.coupling
#print axioms Tantalus.coupling_fork
