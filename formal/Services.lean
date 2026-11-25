/-
  TANTALUS: services that cannot depend on hidden identifiers.

  Lean 4, core library only.  Check with:
      lean -o Mirror.olean Mirror.lean
      LEAN_PATH=. lean Services.lean

  `realizable_observably` in `Mirror.lean` assumes that reads and services do
  not depend on hidden facts.  Here the assumption becomes a theorem for a
  service language.  A state maps each location to its items (identifier and
  type), its gold and a hidden counter that supplies fresh identifiers.  The
  projection of a location is the list of its item types and its gold.  A
  service is a program over

    * commands: move the first item of a type, move gold, mint or sink an item
      of a type, mint or sink gold;
    * guards and replies that are arbitrary functions of the PROJECTION;
    * sequencing, branching and abort (an aborted service writes nothing).

  `services_blind`: on two states with the same projection a service returns
  the same outcome and leaves states with the same projection.

  `realizable_unrepaired`: let every commit `w` of a contained request have the
  projection of the exploit's own write `u w` (this is what the deceptive
  repair guarantees, `Repair.lean`).  Then every run of the router from a fork
  shows the accounts exactly what ONE server shows them that never repairs: it
  executes each request atomically and commits the exploit's writes `u w`.
  No assumption about the services remains.
-/
import Mirror

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Tantalus.Services
open Tantalus

/-- What a location holds.  `ctr` is hidden; the ledger location uses it to
issue fresh identifiers. -/
structure Cell (Ty : Type) where
  items : List (Nat × Ty)
  gold : Nat
  ctr : Nat
deriving DecidableEq

/-- What accounts see of a location: item types and gold. -/
abbrev Obs (Ty : Type) := List Ty × Nat

variable {Loc Ty Acct Rep : Type} [DecidableEq Loc] [DecidableEq Ty]

def ob (c : Cell Ty) : Obs Ty := (c.items.map (fun p => p.2), c.gold)

def obs (s : Loc → Cell Ty) : Loc → Obs Ty := fun k => ob (s k)

/-- Two states have the same projection. -/
def Sim (s t : Loc → Cell Ty) : Prop := ∀ k, ob (s k) = ob (t k)

theorem ob_eq_iff (c d : Cell Ty) :
    ob c = ob d ↔ c.items.map (fun p => p.2) = d.items.map (fun p => p.2) ∧ c.gold = d.gold := by
  simp [ob]

theorem obs_eq {s t : Loc → Cell Ty} (h : Sim s t) : obs s = obs t := funext h

/-- Remove the first item of type `t`. -/
def takeTy (t : Ty) : List (Nat × Ty) → Option ((Nat × Ty) × List (Nat × Ty))
  | [] => none
  | p :: r =>
    if p.2 = t then some (p, r)
    else match takeTy t r with
      | none => none
      | some (x, r') => some (x, p :: r')

theorem takeTy_sim (t : Ty) : ∀ l1 l2 : List (Nat × Ty),
    l1.map (fun p => p.2) = l2.map (fun p => p.2) →
    (takeTy t l1 = none ∧ takeTy t l2 = none) ∨
    ∃ x1 r1 x2 r2, takeTy t l1 = some (x1, r1) ∧ takeTy t l2 = some (x2, r2) ∧
      x1.2 = x2.2 ∧ r1.map (fun p => p.2) = r2.map (fun p => p.2) := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 h
    cases l2 with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | cons b r => simp at h
  | cons a r ih =>
    intro l2 h
    cases l2 with
    | nil => simp at h
    | cons b r2 =>
      simp only [List.map_cons, List.cons.injEq] at h
      by_cases ha : a.2 = t
      · have hb : b.2 = t := by rw [← h.1]; exact ha
        refine Or.inr ⟨a, r, b, r2, ?_, ?_, h.1, h.2⟩
        · simp [takeTy, ha]
        · simp [takeTy, hb]
      · have hb : ¬ b.2 = t := by rw [← h.1]; exact ha
        cases ih r2 h.2 with
        | inl h1 =>
          refine Or.inl ⟨?_, ?_⟩
          · simp [takeTy, ha, h1.1]
          · simp [takeTy, hb, h1.2]
        | inr h1 =>
          obtain ⟨x1, r1, x2, r2', e1, e2, e3, e4⟩ := h1
          refine Or.inr ⟨x1, a :: r1, x2, b :: r2', ?_, ?_, e3, ?_⟩
          · simp [takeTy, ha, e1]
          · simp [takeTy, hb, e2]
          · simp [h.1, e4]

/-- Overwrite one location. -/
def set (s : Loc → Cell Ty) (k : Loc) (c : Cell Ty) : Loc → Cell Ty :=
  fun k' => if k' = k then c else s k'

theorem set_sim {s t : Loc → Cell Ty} (h : Sim s t) (k : Loc) {c d : Cell Ty} (hc : ob c = ob d) :
    Sim (set s k c) (set t k d) := by
  intro k'
  simp only [set]
  split
  · exact hc
  · exact h k'

inductive Cmd (Loc Ty : Type) where
  | moveItem (src dst : Loc) (t : Ty)
  | moveGold (src dst : Loc) (n : Nat)
  | mintItem (dst : Loc) (t : Ty)
  | sinkItem (src : Loc) (t : Ty)
  | mintGold (dst : Loc) (n : Nat)
  | sinkGold (src : Loc) (n : Nat)

/-- One command; `none` when it cannot run.  `led` is the ledger location. -/
def stepCmd (led : Loc) : Cmd Loc Ty → (Loc → Cell Ty) → Option (Loc → Cell Ty)
  | .moveItem src dst t, s =>
    match takeTy t (s src).items with
    | none => none
    | some (x, r) =>
      some (set (set s src { s src with items := r }) dst
        { set s src { s src with items := r } dst with
          items := x :: (set s src { s src with items := r } dst).items })
  | .moveGold src dst n, s =>
    if n ≤ (s src).gold then
      some (set (set s src { s src with gold := (s src).gold - n }) dst
        { set s src { s src with gold := (s src).gold - n } dst with
          gold := (set s src { s src with gold := (s src).gold - n } dst).gold + n })
    else none
  | .mintItem dst t, s =>
    some (set (set s led { s led with ctr := (s led).ctr + 1 }) dst
      { set s led { s led with ctr := (s led).ctr + 1 } dst with
        items := ((s led).ctr, t) :: (set s led { s led with ctr := (s led).ctr + 1 } dst).items })
  | .sinkItem src t, s =>
    match takeTy t (s src).items with
    | none => none
    | some (_, r) => some (set s src { s src with items := r })
  | .mintGold dst n, s => some (set s dst { s dst with gold := (s dst).gold + n })
  | .sinkGold src n, s =>
    if n ≤ (s src).gold then some (set s src { s src with gold := (s src).gold - n }) else none

/-- Both abort, or both continue in states with the same projection. -/
def OSim : Option (Loc → Cell Ty) → Option (Loc → Cell Ty) → Prop
  | some a, some b => Sim a b
  | none, none => True
  | _, _ => False

theorem stepCmd_sim (led : Loc) (c : Cmd Loc Ty) {s t : Loc → Cell Ty} (h : Sim s t) :
    OSim (stepCmd led c s) (stepCmd led c t) := by
  cases c with
  | moveItem src dst ty =>
    have hs := (ob_eq_iff _ _).mp (h src)
    cases takeTy_sim ty _ _ hs.1 with
    | inl h1 => simp [stepCmd, h1.1, h1.2, OSim]
    | inr h1 =>
      obtain ⟨x1, r1, x2, r2, e1, e2, e3, e4⟩ := h1
      simp only [stepCmd, e1, e2, OSim]
      have hA : Sim (set s src { s src with items := r1 }) (set t src { t src with items := r2 }) :=
        set_sim h src ((ob_eq_iff _ _).mpr ⟨e4, hs.2⟩)
      have hd := (ob_eq_iff _ _).mp (hA dst)
      exact set_sim hA dst ((ob_eq_iff _ _).mpr ⟨by simp [e3, hd.1], hd.2⟩)
  | moveGold src dst n =>
    have hs := (ob_eq_iff _ _).mp (h src)
    by_cases hn : n ≤ (s src).gold
    · have hn' : n ≤ (t src).gold := by rw [← hs.2]; exact hn
      simp only [stepCmd, if_pos hn, if_pos hn', OSim]
      have hA : Sim (set s src { s src with gold := (s src).gold - n })
          (set t src { t src with gold := (t src).gold - n }) :=
        set_sim h src ((ob_eq_iff _ _).mpr ⟨hs.1, by simp [hs.2]⟩)
      have hd := (ob_eq_iff _ _).mp (hA dst)
      exact set_sim hA dst ((ob_eq_iff _ _).mpr ⟨hd.1, by simp [hd.2]⟩)
    · have hn' : ¬ n ≤ (t src).gold := by rw [← hs.2]; exact hn
      simp [stepCmd, hn, hn', OSim]
  | mintItem dst ty =>
    simp only [stepCmd, OSim]
    have hl := (ob_eq_iff _ _).mp (h led)
    have hA : Sim (set s led { s led with ctr := (s led).ctr + 1 })
        (set t led { t led with ctr := (t led).ctr + 1 }) :=
      set_sim h led ((ob_eq_iff _ _).mpr ⟨hl.1, hl.2⟩)
    have hd := (ob_eq_iff _ _).mp (hA dst)
    exact set_sim hA dst ((ob_eq_iff _ _).mpr ⟨by simp [hd.1], hd.2⟩)
  | sinkItem src ty =>
    have hs := (ob_eq_iff _ _).mp (h src)
    cases takeTy_sim ty _ _ hs.1 with
    | inl h1 => simp [stepCmd, h1.1, h1.2, OSim]
    | inr h1 =>
      obtain ⟨x1, r1, x2, r2, e1, e2, e3, e4⟩ := h1
      simp only [stepCmd, e1, e2, OSim]
      exact set_sim h src ((ob_eq_iff _ _).mpr ⟨e4, hs.2⟩)
  | mintGold dst n =>
    have hs := (ob_eq_iff _ _).mp (h dst)
    simp only [stepCmd, OSim]
    exact set_sim h dst ((ob_eq_iff _ _).mpr ⟨hs.1, by simp [hs.2]⟩)
  | sinkGold src n =>
    have hs := (ob_eq_iff _ _).mp (h src)
    by_cases hn : n ≤ (s src).gold
    · have hn' : n ≤ (t src).gold := by rw [← hs.2]; exact hn
      simp only [stepCmd, if_pos hn, if_pos hn', OSim]
      exact set_sim h src ((ob_eq_iff _ _).mpr ⟨hs.1, by simp [hs.2]⟩)
    · have hn' : ¬ n ≤ (t src).gold := by rw [← hs.2]; exact hn
      simp [stepCmd, hn, hn', OSim]

/-- Service programs.  A guard is any function of the projection. -/
inductive Prog (Loc Ty : Type) where
  | skip : Prog Loc Ty
  | fail : Prog Loc Ty
  | cmd (c : Cmd Loc Ty) : Prog Loc Ty
  | seq (p q : Prog Loc Ty) : Prog Loc Ty
  | ite (g : (Loc → Obs Ty) → Bool) (p q : Prog Loc Ty) : Prog Loc Ty

def exec (led : Loc) : Prog Loc Ty → (Loc → Cell Ty) → Option (Loc → Cell Ty)
  | .skip, s => some s
  | .fail, _ => none
  | .cmd c, s => stepCmd led c s
  | .seq p q, s =>
    match exec led p s with
    | none => none
    | some s1 => exec led q s1
  | .ite g p q, s => if g (obs s) = true then exec led p s else exec led q s

theorem exec_sim (led : Loc) (p : Prog Loc Ty) :
    ∀ s t : Loc → Cell Ty, Sim s t → OSim (exec led p s) (exec led p t) := by
  induction p with
  | skip => intro s t h; exact h
  | fail => intro s t h; exact True.intro
  | cmd c => intro s t h; exact stepCmd_sim led c h
  | seq p q ihp ihq =>
    intro s t h
    have h1 := ihp s t h
    simp only [exec]
    cases hs : exec led p s with
    | none =>
      cases ht : exec led p t with
      | none => exact True.intro
      | some t1 => rw [hs, ht] at h1; exact h1.elim
    | some s1 =>
      cases ht : exec led p t with
      | none => rw [hs, ht] at h1; exact h1.elim
      | some t1 => rw [hs, ht] at h1; exact ihq s1 t1 h1
  | ite g p q ihp ihq =>
    intro s t h
    simp only [exec]
    rw [obs_eq h]
    by_cases hg : g (obs t) = true
    · simp only [if_pos hg]; exact ihp s t h
    · simp only [if_neg hg]; exact ihq s t h

/-- A service: a program and a reply computed from the projection of the
state it leaves. -/
structure Service (Loc Ty Rep : Type) where
  prog : Prog Loc Ty
  reply : (Loc → Obs Ty) → Rep

/-- The keys a transaction changed. -/
def diff (s s' : Loc → Cell Ty) : Writes Loc (Cell Ty) :=
  fun k => if s' k = s k then none else some (s' k)

theorem upd_diff (s s' : Loc → Cell Ty) : upd (diff s s') s = s' := by
  funext k
  simp only [upd, diff]
  by_cases e : s' k = s k
  · simp [e]
  · simp [e]

/-- The server of a set of services: atomic, deterministic, and an aborted
service writes nothing. -/
def server (owner : Loc → Owner Acct) (led : Loc) :
    Server Loc (Cell Ty) Acct (Service Loc Ty Rep) (Option Rep) where
  owner := owner
  run := fun q s =>
    match exec led q.prog s with
    | none => (fun _ => none, none)
    | some s' => (diff s s', some (q.reply (obs s')))

/-- **Services ignore hidden identifiers.**  On states with the same
projection a service returns the same outcome and leaves states with the same
projection. -/
theorem services_blind (owner : Loc → Owner Acct) (led : Loc) (q : Service Loc Ty Rep)
    (s t : Loc → Cell Ty) (h : Sim s t) :
    ((server owner led).run q s).2 = ((server owner led).run q t).2 ∧
    Sim (upd ((server owner led).run q s).1 s) (upd ((server owner led).run q t).1 t) := by
  have h1 := exec_sim led q.prog s t h
  simp only [server]
  cases hs : exec led q.prog s with
  | none =>
    cases ht : exec led q.prog t with
    | none => exact ⟨rfl, fun k => h k⟩
    | some t1 => rw [hs, ht] at h1; exact h1.elim
  | some s1 =>
    cases ht : exec led q.prog t with
    | none => rw [hs, ht] at h1; exact h1.elim
    | some t1 =>
      rw [hs, ht] at h1
      refine ⟨?_, ?_⟩
      · show some (q.reply (obs s1)) = some (q.reply (obs t1))
        rw [obs_eq h1]
      · show Sim (upd (diff s s1) s) (upd (diff t t1) t)
        rw [upd_diff, upd_diff]
        exact h1

/-- A write with the projection of the repaired write, applied to a state
with the same projection, leaves the same projection. -/
theorem unrepaired_sim {s t : Loc → Cell Ty} {w w0 : Writes Loc (Cell Ty)}
    (hw : ∀ k, ob (upd w s k) = ob (upd w0 s k)) (h : Sim s t) : Sim (upd w s) (upd w0 t) := by
  intro k
  rw [hw k]
  simp only [upd]
  cases w0 k with
  | none => exact h k
  | some v => rfl

/-- The write sets of the contained requests of a run, in order. -/
def frees {Key Val Acct Req Out : Type} :
    List (Label Key Val Acct Req Out) → List (Writes Key Val)
  | [] => []
  | l :: L =>
    match l with
    | Label.free _ w _ => w :: frees L
    | _ => frees L

/-- What accounts observe of a label. -/
abbrev vis (l : Label Loc (Cell Ty) Acct (Service Loc Ty Rep) (Option Rep)) :=
  Label.vis (fun (_ : Loc) (c : Cell Ty) => ob c) l

/-- Every commit `w` of a contained request has the projection of the
exploit's own write `u w`. -/
def Repaired (u : Writes Loc (Cell Ty) → Writes Loc (Cell Ty))
    (s : Loc → Cell Ty) (w : Writes Loc (Cell Ty)) : Prop :=
  ∀ k, ob (upd w s k) = ob (upd (u w) s k)

theorem srun_unrepaired (owner : Loc → Owner Acct) (led : Loc)
    (u : Writes Loc (Cell Ty) → Writes Loc (Cell Ty))
    {s s' : Loc → Cell Ty} {L : List (Label Loc (Cell Ty) Acct (Service Loc Ty Rep) (Option Rep))}
    (h : SRunP (server owner led) (Repaired u) s L s') :
    ∀ t, Sim s t → ∃ L' t', SRun (server owner led) t L' t' ∧
      L'.map vis = L.map vis ∧ frees L' = (frees L).map u ∧ Sim s' t' := by
  induction h with
  | nil s => exact fun t hst => ⟨[], t, SRun.nil t, rfl, rfl, hst⟩
  | cons hs hok _ ih =>
    intro t hst
    cases hs with
    | tau =>
      obtain ⟨L', t', h2, e2, e3, hs2⟩ := ih t hst
      exact ⟨Label.tau :: L', t', SRun.cons (SStep.tau t) h2, by simp [List.map, e2, vis, Label.vis],
        by simp [frees, e3], hs2⟩
    | read v k =>
      obtain ⟨L', t', h2, e2, e3, hs2⟩ := ih t hst
      refine ⟨Label.read v k (t k) :: L', t', SRun.cons (SStep.read v k t) h2, ?_, by simp [frees, e3], hs2⟩
      simp [List.map, e2, vis, Label.vis, hst k]
    | atomic a q =>
      have hb := services_blind owner led q _ t hst
      obtain ⟨L', t', h2, e2, e3, hs2⟩ := ih _ hb.2
      refine ⟨Label.atomic a q ((server owner led).run q t).2 :: L', t',
        SRun.cons (SStep.atomic a q t) h2, ?_, by simp [frees, e3], hs2⟩
      simp [List.map, e2, vis, Label.vis, hb.1]
    | free a w o =>
      have hw := hok a w o rfl
      obtain ⟨L', t', h2, e2, e3, hs2⟩ := ih _ (unrepaired_sim hw hst)
      exact ⟨Label.free a (u w) o :: L', t', SRun.cons (SStep.free a (u w) o t) h2,
        by simp [List.map, e2, vis, Label.vis], by simp [frees, e3], hs2⟩

/-- **Realizability by the server that never repairs.**  For services of the
language above, if every commit `w` of a contained request has the projection
of the exploit's own write `u w`, then every run of the router from a fork
shows the accounts exactly what one server shows them that executes every
request atomically and commits the exploit's writes unrepaired. -/
theorem realizable_unrepaired (owner : Loc → Owner Acct) (led : Loc)
    (u : Writes Loc (Cell Ty) → Writes Loc (Cell Ty))
    {s : Loc → Cell Ty} {C : Acct → Prop} {c : Config Loc (Cell Ty) Acct}
    {L : List (Label Loc (Cell Ty) Acct (Service Loc Ty Rep) (Option Rep))}
    (h : RunP (server owner led) (Repaired u) (fork s C) L c) :
    ∃ L' t', SRun (server owner led) s L' t' ∧
      L'.map vis = L.map vis ∧ frees L' = (frees L).map u ∧ Sim c.S t' :=
  srun_unrepaired owner led u (runP_sim h (fun _ _ => rfl)) s (fun _ => rfl)

end Tantalus.Services

#print axioms Tantalus.Services.services_blind
#print axioms Tantalus.Services.realizable_unrepaired
