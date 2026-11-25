/-
  TANTALUS: machine-checked existence part of the deceptive-repair theorem.

  Lean 4, core library only.  Check with:   lean Repair.lean

  A state has a part that accounts see (which item types sit at which
  location, and the gold amounts) and a hidden part (item identifiers and the
  economy ledger: mints, sinks, mint reasons, gold minted and sunk).

  `repair_exists`: for EVERY state `I'`, in particular for the state `I ⊕ Δ`
  that an exploit leaves behind, there is a state `J` with the same projection
  that satisfies every hidden constraint of Σ except the legitimacy of mint
  reasons: mint-once, provenance, single-location, sink-once, no-resurrection,
  no-vanish and gold conservation.

  `no_repair`: a constraint that is determined by the projection cannot be
  repaired by changing hidden facts.

  `repair_local`: the repair is local.  If the state before the transaction is
  valid and the transaction changed facts of the identifiers in a set T only,
  a repaired state exists that keeps every fact of every identifier outside T;
  every other holding in it is a fresh honeytoken, and one entry of the gold
  ledger changes.  A repair therefore needs to change facts of T only, which is
  what the O(|Delta|) bound of the paper rests on (running time itself is not
  formalised).  The testbed also checks at run time that each repair of its
  implementation leaves the projection unchanged and the hidden constraints
  satisfied (conformance.py).
-/

set_option linter.deprecated false

namespace Tantalus.Repair

variable {Loc Ty : Type}

/-- An item identifier.  The type of an item is a function of its identifier;
we carry it in the identifier. -/
abbrev Id (Ty : Type) := Nat × Ty

/-- A state of the economy. -/
structure St (Loc Ty : Type) where
  /-- holdings: (location, identifier), with repetitions if an identifier is duplicated -/
  inv : List (Loc × Id Ty)
  /-- gold amounts, one per account -/
  gold : List Nat
  /-- number of mint facts of an identifier -/
  minted : Id Ty → Nat
  /-- number of sink facts of an identifier -/
  sunk : Id Ty → Nat
  /-- the identifier's mint reason is a honeytoken (not a legitimate source) -/
  honey : Id Ty → Prop
  goldMinted : Nat
  goldSunk : Nat

def total : List Nat → Nat
  | [] => 0
  | x :: r => x + total r

/-- What accounts see: item types per location, and gold. -/
def proj (s : St Loc Ty) : List (Loc × Ty) × List Nat :=
  (s.inv.map (fun p => (p.1, p.2.2)), s.gold)

/-- Every constraint of Σ over hidden facts except the legitimacy of mint reasons. -/
structure SigmaHidden (s : St Loc Ty) : Prop where
  mint_once : ∀ i, s.minted i ≤ 1
  provenance : ∀ p, p ∈ s.inv → 1 ≤ s.minted p.2
  single_location : (s.inv.map (fun p => p.2)).Nodup
  sink_once : ∀ i, s.sunk i ≤ 1
  no_resurrection : ∀ p, p ∈ s.inv → s.sunk p.2 = 0
  no_vanish : ∀ i, 1 ≤ s.minted i → 1 ≤ s.sunk i ∨ ∃ l, (l, i) ∈ s.inv
  conservation : total s.gold + s.goldSunk = s.goldMinted

/-- The remaining, relaxed constraint. -/
def LegitSource (s : St Loc Ty) : Prop := ∀ i, 1 ≤ s.minted i → ¬ s.honey i

/-- Give the visible items fresh serial numbers `k, k+1, ...`. -/
def number : Nat → List (Loc × Ty) → List (Loc × Id Ty)
  | _, [] => []
  | k, (l, t) :: r => (l, (k, t)) :: number (k + 1) r

theorem number_proj (k : Nat) (V : List (Loc × Ty)) :
    (number k V).map (fun p => (p.1, p.2.2)) = V := by
  induction V generalizing k with
  | nil => rfl
  | cons a r ih =>
    cases a with
    | mk l t => simp [number, ih]

theorem number_ge (k : Nat) (V : List (Loc × Ty)) :
    ∀ p, p ∈ number k V → k ≤ p.2.1 := by
  induction V generalizing k with
  | nil => intro p hp; simp [number] at hp
  | cons a r ih =>
    cases a with
    | mk l t =>
      intro p hp
      simp only [number, List.mem_cons] at hp
      cases hp with
      | inl h => rw [h]; exact Nat.le_refl k
      | inr h => exact Nat.le_of_succ_le (ih (k + 1) p h)

theorem number_nodup (k : Nat) (V : List (Loc × Ty)) :
    ((number k V).map (fun p => p.2)).Nodup := by
  induction V generalizing k with
  | nil => simp [number]
  | cons a r ih =>
    cases a with
    | mk l t =>
      simp only [number, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih (k + 1)⟩
      intro hmem
      obtain ⟨p, hp, e⟩ := List.mem_map.mp hmem
      have h1 := number_ge (k + 1) r p hp
      rw [e] at h1
      exact Nat.not_succ_le_self k h1

open Classical in
/-- The repaired state built from a projection: fresh identifiers, each minted
once as a honeytoken and never sunk, and a gold ledger that balances. -/
noncomputable def build (V : List (Loc × Ty)) (g : List Nat) : St Loc Ty where
  inv := number 0 V
  gold := g
  minted := fun i => if i ∈ (number 0 V).map (fun p => p.2) then 1 else 0
  sunk := fun _ => 0
  honey := fun _ => True
  goldMinted := total g
  goldSunk := 0

theorem build_proj (V : List (Loc × Ty)) (g : List Nat) : proj (build V g) = (V, g) := by
  simp [proj, build, number_proj]

theorem build_valid (V : List (Loc × Ty)) (g : List Nat) : SigmaHidden (build V g) where
  mint_once := by
    intro i
    simp only [build]
    split <;> simp
  provenance := by
    intro p hp
    have hmem : p.2 ∈ (number 0 V).map (fun p => p.2) := List.mem_map.mpr ⟨p, hp, rfl⟩
    simp only [build]
    rw [if_pos hmem]
    exact Nat.le_refl 1
  single_location := number_nodup 0 V
  sink_once := by intro i; simp [build]
  no_resurrection := by intro p _; rfl
  no_vanish := by
    intro i hi
    refine Or.inr ?_
    have hmem : i ∈ (number 0 V).map (fun p => p.2) := by
      apply Classical.byContradiction
      intro hn
      simp only [build] at hi
      rw [if_neg hn] at hi
      exact Nat.not_succ_le_zero 0 hi
    obtain ⟨p, hp, e⟩ := List.mem_map.mp hmem
    refine ⟨p.1, ?_⟩
    have hp' : (p.1, i) = p := by rw [← e]
    rw [hp']
    exact hp
  conservation := by simp [build]

/-- **Deceptive repair, existence.**  Whatever an exploit did to the hidden
facts, some state shows the accounts the same thing and satisfies every hidden
constraint of Σ except the legitimacy of mint reasons. -/
theorem repair_exists (I' : St Loc Ty) : ∃ J : St Loc Ty, proj J = proj I' ∧ SigmaHidden J :=
  ⟨build (proj I').1 (proj I').2, build_proj _ _, build_valid _ _⟩

/-- **Deceptive repair, impossibility.**  A constraint determined by the
projection that the exploit's state violates is violated by every state with
that projection: no change of hidden facts repairs it. -/
theorem no_repair (P : List (Loc × Ty) × List Nat → Prop) (I' J : St Loc Ty)
    (hbad : ¬ P (proj I')) (hproj : proj J = proj I') : ¬ P (proj J) := by
  rw [hproj]
  exact hbad

/-- The repair is a real relaxation: a state with an item and only honeytoken
mints violates the legitimacy of mint reasons, as intended. -/
theorem build_not_legit (l : Loc) (t : Ty) (V : List (Loc × Ty)) (g : List Nat) :
    ¬ LegitSource (build ((l, t) :: V) g) := by
  intro h
  have hmem : ((0, t) : Id Ty) ∈ (number 0 ((l, t) :: V)).map (fun p => p.2) := by
    simp [number]
  have h1 : 1 ≤ (build ((l, t) :: V) g).minted (0, t) := by
    simp only [build]
    rw [if_pos hmem]
    exact Nat.le_refl 1
  exact h (0, t) h1 trivial

/-! ### Locality

The repair above rebuilds every hidden fact.  The repair of the paper is local:
a transaction touches a set `T` of identifiers, and the repair changes facts of
those identifiers only (and one entry of the gold ledger).  `I` is the valid
state before the transaction, `I'` the state it leaves, which agrees with `I`
on every identifier outside `T`; identifiers with serial number `N` or more are
unused. -/

open Classical in
/-- Number of holdings of identifier `i`. -/
noncomputable def occ (i : Id Ty) : List (Loc × Id Ty) → Nat
  | [] => 0
  | p :: r => (if p.2 = i then 1 else 0) + occ i r

theorem occ_pos_of_mem (i : Id Ty) (V : List (Loc × Id Ty)) (l : Loc) (h : (l, i) ∈ V) :
    1 ≤ occ i V := by
  induction V with
  | nil => simp at h
  | cons p r ih =>
    simp only [List.mem_cons] at h
    cases h with
    | inl e => subst e; simp [occ]
    | inr h => have := ih h; simp only [occ]; omega

theorem mem_of_occ_pos (i : Id Ty) (V : List (Loc × Id Ty)) (h : 1 ≤ occ i V) :
    ∃ l, (l, i) ∈ V := by
  induction V with
  | nil => simp [occ] at h
  | cons p r ih =>
    by_cases e : p.2 = i
    · exact ⟨p.1, by rw [← e]; simp⟩
    · simp only [occ, if_neg e] at h
      obtain ⟨l, hl⟩ := ih (by omega)
      exact ⟨l, List.mem_cons_of_mem _ hl⟩

theorem occ_le_one_of_nodup (i : Id Ty) (V : List (Loc × Id Ty))
    (h : (V.map (fun p => p.2)).Nodup) : occ i V ≤ 1 := by
  induction V with
  | nil => simp [occ]
  | cons p r ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    have h2 := ih h.2
    by_cases e : p.2 = i
    · have h0 : occ i r = 0 := by
        apply Classical.byContradiction
        intro hn
        obtain ⟨l, hl⟩ := mem_of_occ_pos i r (by omega)
        apply h.1
        rw [e]
        exact List.mem_map.mpr ⟨(l, i), hl, rfl⟩
      simp only [occ, if_pos e]; omega
    · simp only [occ, if_neg e]; omega

/-- The transaction changed no fact of an identifier outside `T`. -/
structure AgreeOutside (T : Id Ty → Prop) (I I' : St Loc Ty) : Prop where
  held : ∀ i, ¬ T i → occ i I'.inv = occ i I.inv
  minted : ∀ i, ¬ T i → I'.minted i = I.minted i
  sunk : ∀ i, ¬ T i → I'.sunk i = I.sunk i

open Classical in
/-- Give the holdings of touched identifiers fresh serial numbers `k, k+1, ...`
and keep every other holding. -/
noncomputable def renum (T : Id Ty → Prop) : Nat → List (Loc × Id Ty) → List (Loc × Id Ty)
  | _, [] => []
  | k, p :: r => if T p.2 then (p.1, (k, p.2.2)) :: renum T (k + 1) r else p :: renum T k r

theorem renum_proj (T : Id Ty → Prop) (k : Nat) (V : List (Loc × Id Ty)) :
    (renum T k V).map (fun p => (p.1, p.2.2)) = V.map (fun p => (p.1, p.2.2)) := by
  induction V generalizing k with
  | nil => rfl
  | cons p r ih =>
    by_cases h : T p.2
    · simp [renum, if_pos h, ih]
    · simp [renum, if_neg h, ih]

theorem renum_mem (T : Id Ty → Prop) (k : Nat) (V : List (Loc × Id Ty)) :
    ∀ q, q ∈ renum T k V → (q ∈ V ∧ ¬ T q.2) ∨ k ≤ q.2.1 := by
  induction V generalizing k with
  | nil => intro q hq; simp [renum] at hq
  | cons p r ih =>
    intro q hq
    by_cases h : T p.2
    · simp only [renum, if_pos h, List.mem_cons] at hq
      cases hq with
      | inl e => right; rw [e]; exact Nat.le_refl k
      | inr hq =>
        cases ih (k + 1) q hq with
        | inl h1 => exact Or.inl ⟨List.mem_cons_of_mem _ h1.1, h1.2⟩
        | inr h1 => exact Or.inr (Nat.le_of_succ_le h1)
    · simp only [renum, if_neg h, List.mem_cons] at hq
      cases hq with
      | inl e => left; rw [e]; exact ⟨List.mem_cons_self, h⟩
      | inr hq =>
        cases ih k q hq with
        | inl h1 => exact Or.inl ⟨List.mem_cons_of_mem _ h1.1, h1.2⟩
        | inr h1 => exact Or.inr h1

theorem renum_keep (T : Id Ty → Prop) (k : Nat) (V : List (Loc × Id Ty)) :
    ∀ p, p ∈ V → ¬ T p.2 → p ∈ renum T k V := by
  induction V generalizing k with
  | nil => intro p hp; simp at hp
  | cons a r ih =>
    intro p hp hT
    simp only [List.mem_cons] at hp
    by_cases h : T a.2
    · simp only [renum, if_pos h, List.mem_cons]
      cases hp with
      | inl e => rw [e] at hT; exact absurd h hT
      | inr hp => exact Or.inr (ih (k + 1) p hp hT)
    · simp only [renum, if_neg h, List.mem_cons]
      cases hp with
      | inl e => exact Or.inl e
      | inr hp => exact Or.inr (ih k p hp hT)

theorem renum_nodup (T : Id Ty → Prop) (N : Nat) (k : Nat) (V : List (Loc × Id Ty))
    (hk : N ≤ k) (hlt : ∀ p, p ∈ V → p.2.1 < N) (hocc : ∀ i, ¬ T i → occ i V ≤ 1) :
    ((renum T k V).map (fun p => p.2)).Nodup := by
  induction V generalizing k with
  | nil => simp [renum]
  | cons a r ih =>
    have hlt' : ∀ p, p ∈ r → p.2.1 < N := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
    have hocc' : ∀ i, ¬ T i → occ i r ≤ 1 := by
      intro i hi
      have := hocc i hi
      simp only [occ] at this
      omega
    by_cases h : T a.2
    · simp only [renum, if_pos h, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih (k + 1) (Nat.le_succ_of_le hk) hlt' hocc'⟩
      intro hmem
      obtain ⟨q, hq, e⟩ := List.mem_map.mp hmem
      cases renum_mem T (k + 1) r q hq with
      | inl h1 =>
        have h2 := hlt' q h1.1
        rw [e] at h2
        simp at h2
        omega
      | inr h1 =>
        rw [e] at h1
        simp at h1
        omega
    · simp only [renum, if_neg h, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih k hk hlt' hocc'⟩
      intro hmem
      obtain ⟨q, hq, e⟩ := List.mem_map.mp hmem
      cases renum_mem T k r q hq with
      | inl h1 =>
        have h2 : 1 ≤ occ a.2 r := occ_pos_of_mem a.2 r q.1 (by rw [← e]; exact h1.1)
        have h3 := hocc a.2 h
        simp only [occ] at h3
        simp at h3
        omega
      | inr h1 =>
        have h2 := hlt a List.mem_cons_self
        rw [e] at h1
        omega

open Classical in
/-- The local repair of `I'`: holdings of touched identifiers become fresh
honeytokens, a touched identifier that was minted is recorded as sunk, and the
gold ledger is balanced on the mint side.  Nothing else changes. -/
noncomputable def repairLocal (T : Id Ty → Prop) (N : Nat) (I' : St Loc Ty) : St Loc Ty where
  inv := renum T N I'.inv
  gold := I'.gold
  minted := fun i =>
    if i.1 < N then (if T i then (if 1 ≤ I'.minted i then 1 else 0) else I'.minted i)
    else (if i ∈ (renum T N I'.inv).map (fun p => p.2) then 1 else 0)
  sunk := fun i =>
    if i.1 < N then (if T i then (if 1 ≤ I'.minted i then 1 else 0) else I'.sunk i) else 0
  honey := fun i => if i.1 < N then I'.honey i else True
  goldMinted := total I'.gold + I'.goldSunk
  goldSunk := I'.goldSunk

/-- **Deceptive repair, locality.**  If the state before the transaction is
valid and the transaction changed facts of identifiers in `T` only, a repaired
state exists that shows the accounts the same thing, satisfies every hidden
constraint except the legitimacy of mint reasons, keeps every fact of every
identifier outside `T`, and in which every other holding is a fresh
honeytoken. -/
theorem repair_local (T : Id Ty → Prop) (N : Nat) (I I' : St Loc Ty)
    (hI : SigmaHidden I) (hag : AgreeOutside T I I')
    (hheld : ∀ p, p ∈ I'.inv → p.2.1 < N) :
    ∃ J : St Loc Ty, proj J = proj I' ∧ SigmaHidden J ∧
      (∀ i, i.1 < N → ¬ T i → J.minted i = I'.minted i ∧ J.sunk i = I'.sunk i ∧
        (J.honey i ↔ I'.honey i)) ∧
      (∀ p, p ∈ I'.inv → ¬ T p.2 → p ∈ J.inv) ∧
      (∀ q, q ∈ J.inv → (q ∈ I'.inv ∧ ¬ T q.2) ∨ N ≤ q.2.1) ∧
      J.gold = I'.gold ∧ J.goldSunk = I'.goldSunk := by
  refine ⟨repairLocal T N I', ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp [proj, repairLocal, renum_proj]
  · have hocc : ∀ i, ¬ T i → occ i I'.inv ≤ 1 := by
      intro i hi
      rw [hag.held i hi]
      exact occ_le_one_of_nodup i I.inv hI.single_location
    have hback : ∀ q, q ∈ I'.inv → ¬ T q.2 → ∃ l, (l, q.2) ∈ I.inv := by
      intro q hq hT
      have h1 : 1 ≤ occ q.2 I'.inv := occ_pos_of_mem q.2 I'.inv q.1 hq
      rw [hag.held q.2 hT] at h1
      exact mem_of_occ_pos q.2 I.inv h1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      simp only [repairLocal]
      by_cases h1 : i.1 < N
      · by_cases h2 : T i
        · simp only [if_pos h1, if_pos h2]; split <;> omega
        · simp only [if_pos h1, if_neg h2]; rw [hag.minted i h2]; exact hI.mint_once i
      · simp only [if_neg h1]; split <;> omega
    · intro q hq
      simp only [repairLocal] at hq ⊢
      cases renum_mem T N I'.inv q hq with
      | inl h =>
        have h1 := hheld q h.1
        simp only [if_pos h1, if_neg h.2]
        rw [hag.minted q.2 h.2]
        obtain ⟨l, hl⟩ := hback q h.1 h.2
        exact hI.provenance (l, q.2) hl
      | inr h =>
        have h1 : ¬ q.2.1 < N := by omega
        simp only [if_neg h1]
        rw [if_pos (List.mem_map.mpr ⟨q, hq, rfl⟩)]
        exact Nat.le_refl 1
    · exact renum_nodup T N N I'.inv (Nat.le_refl N) hheld hocc
    · intro i
      simp only [repairLocal]
      by_cases h1 : i.1 < N
      · by_cases h2 : T i
        · simp only [if_pos h1, if_pos h2]; split <;> omega
        · simp only [if_pos h1, if_neg h2]; rw [hag.sunk i h2]; exact hI.sink_once i
      · simp only [if_neg h1]; omega
    · intro q hq
      simp only [repairLocal] at hq ⊢
      cases renum_mem T N I'.inv q hq with
      | inl h =>
        have h1 := hheld q h.1
        simp only [if_pos h1, if_neg h.2]
        rw [hag.sunk q.2 h.2]
        obtain ⟨l, hl⟩ := hback q h.1 h.2
        exact hI.no_resurrection (l, q.2) hl
      | inr h =>
        have h1 : ¬ q.2.1 < N := by omega
        simp only [if_neg h1]
    · intro i hi
      simp only [repairLocal] at hi ⊢
      by_cases h1 : i.1 < N
      · by_cases h2 : T i
        · simp only [if_pos h1, if_pos h2] at hi ⊢
          left
          by_cases h3 : 1 ≤ I'.minted i
          · simp only [if_pos h3]; exact Nat.le_refl 1
          · simp only [if_neg h3] at hi; omega
        · simp only [if_pos h1, if_neg h2] at hi ⊢
          rw [hag.minted i h2] at hi
          cases hI.no_vanish i hi with
          | inl h3 => left; rw [hag.sunk i h2]; exact h3
          | inr h3 =>
            right
            obtain ⟨l, hl⟩ := h3
            have h4 : 1 ≤ occ i I'.inv := by
              rw [hag.held i h2]; exact occ_pos_of_mem i I.inv l hl
            obtain ⟨l', hl'⟩ := mem_of_occ_pos i I'.inv h4
            exact ⟨l', renum_keep T N I'.inv (l', i) hl' h2⟩
      · simp only [if_neg h1] at hi
        right
        by_cases h3 : i ∈ (renum T N I'.inv).map (fun p => p.2)
        · obtain ⟨p, hp, e⟩ := List.mem_map.mp h3
          refine ⟨p.1, ?_⟩
          have hp' : (p.1, i) = p := by rw [← e]
          rw [hp']
          exact hp
        · rw [if_neg h3] at hi; omega
    · simp [repairLocal]
  · intro i h1 h2
    simp only [repairLocal, if_pos h1, if_neg h2]
    exact ⟨trivial, trivial, trivial⟩
  · intro p hp hT
    exact renum_keep T N I'.inv p hp hT
  · intro q hq
    exact renum_mem T N I'.inv q hq

end Tantalus.Repair

#print axioms Tantalus.Repair.repair_exists
#print axioms Tantalus.Repair.no_repair
#print axioms Tantalus.Repair.repair_local
