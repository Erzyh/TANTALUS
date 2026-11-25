/-
  TANTALUS: a verified run-time checker for router transitions.

  Lean 4, core library only.  Build and run:
      lean -o Mirror.olean Mirror.lean
      LEAN_PATH=. lean --run Checker.lean < trace.tsv

  The Python router logs every transition it makes: the contained set before
  and after, the caller, the keys it wrote in R and in S with their new
  values, and the outcomes.  The functions `checkMove`, `checkShadow`,
  `checkReal`, `checkBoth` and `checkReroute` below decide whether a logged transition
  satisfies the guards of the corresponding step of the model in
  `Mirror.lean`.  The theorems `move_sound`, `shadow_sound`, `real_sound`,
  `both_sound` and `reroute_sound` prove that an accepted transition IS that step of the model,
  for every state of the two worlds.  `main` runs these very functions on a
  trace, so the decision "this transition of the implementation is a step of
  the model" is made by proved code and not by a test oracle written by hand.

  What stays outside the proof: the logger (it maps the implementation's
  operations to keys and reads their values) and the fact that the logged
  execution in S is the server's own execution, which the testbed establishes
  by an independent execution on a copy of S (`conformance.py`).
-/
import Mirror

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Tantalus.Checker
open Tantalus

variable {Key Val Acct Req Out : Type}
variable [DecidableEq Key] [DecidableEq Val] [DecidableEq Acct] [DecidableEq Out]

/-- The contained set given as a list. -/
def inC (C : List Acct) : Acct → Prop := fun a => a ∈ C

def covB (C : List Acct) : Owner Acct → Bool
  | .accts l => l.any (fun a => decide (a ∈ C))
  | .priv => true
  | .agg => true

theorem covB_sound (C : List Acct) (o : Owner Acct) (h : covB C o = true) : o.cov (inC C) := by
  cases o with
  | accts l =>
    simp only [covB, List.any_eq_true, decide_eq_true_eq] at h
    exact h
  | priv => trivial
  | agg => trivial

theorem covB_complete (C : List Acct) (o : Owner Acct) (h : o.cov (inC C)) : covB C o = true := by
  cases o with
  | accts l =>
    simp only [covB, List.any_eq_true, decide_eq_true_eq]
    exact h
  | priv => rfl
  | agg => rfl

/-- A logged write list as a write set (the first entry of a key counts). -/
def toW (w : List (Key × Val)) : Writes Key Val :=
  fun k => (w.find? (fun p => decide (p.1 = k))).map (fun p => p.2)

theorem toW_some {w : List (Key × Val)} {k : Key} {v : Val} (h : toW w k = some v) :
    ∃ p, p ∈ w ∧ p.1 = k := by
  simp only [toW] at h
  cases e : w.find? (fun p => decide (p.1 = k)) with
  | none => rw [e] at h; simp at h
  | some p =>
    have hm := List.mem_of_find?_eq_some e
    have hp := List.find?_some e
    simp only [decide_eq_true_eq] at hp
    exact ⟨p, hm, hp⟩

theorem toW_none {w : List (Key × Val)} {k : Key} (h : ∀ p, p ∈ w → p.1 ≠ k) : toW w k = none := by
  simp only [toW]
  have e : w.find? (fun p => decide (p.1 = k)) = none := by
    rw [List.find?_eq_none]
    intro p hp
    simp only [decide_eq_true_eq]
    exact h p hp
  rw [e]
  rfl

def subB (C C' : List Acct) : Bool := C.all (fun a => decide (a ∈ C'))

theorem subB_sound {C C' : List Acct} (h : subB C C' = true) : ∀ b, inC C b → inC C' b := by
  simp only [subB, List.all_eq_true, decide_eq_true_eq] at h
  exact h

/-- Every written key is contained. -/
def coveredB (owner : Key → Owner Acct) (C' : List Acct) (w : List (Key × Val)) : Bool :=
  w.all (fun p => covB C' (owner p.1))

theorem coveredB_sound {owner : Key → Owner Acct} {C' : List Acct} {w : List (Key × Val)}
    (h : coveredB owner C' w = true) : ∀ k v, toW w k = some v → (owner k).cov (inC C') := by
  intro k v hkv
  obtain ⟨p, hp, e⟩ := toW_some hkv
  simp only [coveredB, List.all_eq_true] at h
  rw [← e]
  exact covB_sound C' _ (h p hp)

/-- Outside the contained keys the two write lists write the same. -/
def agreeB (owner : Key → Owner Acct) (C : List Acct) (wR wS : List (Key × Val)) : Bool :=
  (wR ++ wS).all (fun p => covB C (owner p.1) || decide (toW wR p.1 = toW wS p.1))

theorem agreeB_sound {owner : Key → Owner Acct} {C : List Acct} {wR wS : List (Key × Val)}
    (h : agreeB owner C wR wS = true) :
    ∀ k, ¬ (owner k).cov (inC C) → toW wR k = toW wS k := by
  intro k hk
  simp only [agreeB, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  by_cases hm : ∃ p, p ∈ wR ++ wS ∧ p.1 = k
  · obtain ⟨p, hp, e⟩ := hm
    cases h p hp with
    | inl hc => rw [e] at hc; exact absurd (covB_sound C _ hc) hk
    | inr he => rw [e] at he; exact he
  · have hR : toW wR k = none :=
      toW_none (fun p hp e => hm ⟨p, List.mem_append.mpr (Or.inl hp), e⟩)
    have hS : toW wS k = none :=
      toW_none (fun p hp e => hm ⟨p, List.mem_append.mpr (Or.inr hp), e⟩)
    rw [hR, hS]

def checkMove (C C' : List Acct) : Bool := subB C C'

def checkShadow (owner : Key → Owner Acct) (C C' : List Acct) (a : Acct) (w : List (Key × Val)) : Bool :=
  decide (a ∈ C) && subB C C' && coveredB owner C' w

def checkReal (owner : Key → Owner Acct) (C C' : List Acct) (a : Acct)
    (wR wS : List (Key × Val)) (oR oS : Out) : Bool :=
  decide (¬ a ∈ C) && subB C C' && subB C' C && agreeB owner C wR wS && decide (oR = oS)

def checkBoth (owner : Key → Owner Acct) (C C' : List Acct) (wR wS : List (Key × Val)) : Bool :=
  subB C C' && subB C' C && agreeB owner C wR wS

def checkReroute (owner : Key → Owner Acct) (C C' : List Acct) (a : Acct) (wS : List (Key × Val)) : Bool :=
  decide (¬ a ∈ C) && decide (a ∈ C') && subB C C' && coveredB owner C' wS

/-- An accepted move is the model's `move` step. -/
theorem move_sound (M : Server Key Val Acct Req Out) (R S : Key → Val) {C C' : List Acct}
    (h : checkMove C C' = true) :
    Step true true true M { R := R, S := S, C := inC C } Label.tau { R := R, S := S, C := inC C' } :=
  Step.move (inC C') (subB_sound h)

/-- An accepted commit of a contained request is the model's `shadow` step. -/
theorem shadow_sound (M : Server Key Val Acct Req Out) (R S : Key → Val) {C C' : List Acct}
    {a : Acct} {w : List (Key × Val)} (o : Out) (h : checkShadow M.owner C C' a w = true) :
    Step true true true M { R := R, S := S, C := inC C } (Label.free a (toW w) o)
      { R := R, S := upd (toW w) S, C := inC C' } := by
  simp only [checkShadow, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Step.shadow a (toW w) o (inC C') h.1.1 (subB_sound h.1.2) (fun _ => coveredB_sound h.2)

/-- An accepted commit in R is the model's `real` step, whenever the logged
execution in S is the server's execution of the request on S. -/
theorem real_sound (M : Server Key Val Acct Req Out) (R S : Key → Val) {C C' : List Acct}
    {a : Acct} {wR wS : List (Key × Val)} {oR oS : Out} (q : Req)
    (hrun : M.run q S = (toW wS, oS)) (h : checkReal M.owner C C' a wR wS oR oS = true) :
    Step true true true M { R := R, S := S, C := inC C } (Label.atomic a q oR)
      { R := upd (toW wR) R, S := upd (toW wS) S, C := inC C' } := by
  simp only [checkReal, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha, h1⟩, h2⟩, hag⟩, ho⟩ := h
  have e1 : (M.run q S).1 = toW wS := by rw [hrun]
  have e2 : (M.run q S).2 = oS := by rw [hrun]
  have eC : inC C' = inC C :=
    funext (fun b => propext ⟨subB_sound h2 b, subB_sound h1 b⟩)
  rw [eC, ← e1]
  refine Step.real a q (toW wR) oR ha (fun _ k hk => ?_) (fun _ => ?_)
  · show toW wR k = (M.run q S).1 k
    rw [e1]
    exact agreeB_sound hag k hk
  · show oR = (M.run q S).2
    rw [e2]
    exact ho

/-- An accepted commit in both worlds is the model's `both` step. -/
theorem both_sound (M : Server Key Val Acct Req Out) (R S : Key → Val) {C C' : List Acct}
    (a : Acct) {wR wS : List (Key × Val)} (o : Out) (h : checkBoth M.owner C C' wR wS = true) :
    Step true true true M { R := R, S := S, C := inC C } (Label.free a (toW wS) o)
      { R := upd (toW wR) R, S := upd (toW wS) S, C := inC C' } := by
  simp only [checkBoth, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, hag⟩ := h
  have eC : inC C' = inC C :=
    funext (fun b => propext ⟨subB_sound h2 b, subB_sound h1 b⟩)
  rw [eC]
  exact Step.both a (toW wR) (toW wS) o (fun _ k hk => agreeB_sound hag k hk)

/-- An accepted reroute is the model's `reroute` step. -/
theorem reroute_sound (M : Server Key Val Acct Req Out) (R S : Key → Val) {C C' : List Acct}
    {a : Acct} {wS : List (Key × Val)} {oS : Out} (q : Req)
    (hrun : M.run q S = (toW wS, oS)) (h : checkReroute M.owner C C' a wS = true) :
    Step true true true M { R := R, S := S, C := inC C } (Label.atomic a q oS)
      { R := R, S := upd (toW wS) S, C := inC C' } := by
  simp only [checkReroute, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha, hin⟩, hsub⟩, hcov⟩ := h
  have e1 : (M.run q S).1 = toW wS := by rw [hrun]
  have e2 : (M.run q S).2 = oS := by rw [hrun]
  rw [← e1, ← e2]
  refine Step.reroute a q (inC C') ha (subB_sound hsub) hin (fun _ k v hkv => ?_)
  have hkv' : toW wS k = some v := by
    have : (M.run q S).1 k = some v := hkv
    rw [e1] at this
    exact this
  exact coveredB_sound hcov k v hkv'

/-! ### The trace format

One transition per line, tab-separated:
`kind  caller  C  C'  wR  wS  oR  oS`.
`C` and `C'` are comma-separated account names.  A write list is a
`;`-separated list of `key=value`.  A key names its owners:
`a|<account>`, `l|<listing>|<seller>`, `m|<mail>|<owner>+<owner>`, and
`p|...` for private state. -/

def ownerOf (k : String) : Owner String :=
  match k.splitOn "|" with
  | ["a", cid] => Owner.accts [cid]
  | ["l", _, seller] => Owner.accts [seller]
  | ["m", _, os] => Owner.accts (os.splitOn "+")
  | "p" :: _ => Owner.priv
  | _ => Owner.accts []

def parseList (s : String) : List String := if s = "" then [] else s.splitOn ","

def parseWrites (s : String) : List (String × String) :=
  if s = "" then [] else
    (s.splitOn ";").filterMap (fun e =>
      match e.splitOn "=" with
      | [] => none
      | k :: rest => some (k, "=".intercalate rest))

/-- `none` for a malformed line, otherwise the kind and the checker's verdict. -/
def checkLine (line : String) : Option (String × Bool) :=
  match line.splitOn "\t" with
  | [kind, a, c, c', wR, wS, oR, oS] =>
    let C := parseList c
    let C' := parseList c'
    if kind = "move" then some (kind, checkMove C C')
    else if kind = "shadow" then some (kind, checkShadow ownerOf C C' a (parseWrites wS))
    else if kind = "real" then
      some (kind, checkReal ownerOf C C' a (parseWrites wR) (parseWrites wS) oR oS)
    else if kind = "both" then some (kind, checkBoth ownerOf C C' (parseWrites wR) (parseWrites wS))
    else if kind = "reroute" then some (kind, checkReroute ownerOf C C' a (parseWrites wS))
    else none
  | _ => none

end Tantalus.Checker

open Tantalus.Checker in
partial def loop (h : IO.FS.Stream) (n ok bad malformed : Nat) (first : List Nat)
    (kinds : List (String × Nat)) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then
    IO.println s!"transitions {n} accepted {ok} rejected {bad} malformed {malformed}"
    for (k, c) in kinds do
      IO.println s!"kind {k} {c}"
    IO.println s!"first_rejected {first.reverse}"
  else
    let l := (line.replace "\n" "").replace "\r" ""
    match checkLine l with
    | none => loop h (n + 1) ok bad (malformed + 1) (if first.length < 10 then (n + 1) :: first else first) kinds
    | some (kind, true) =>
      let kinds := match kinds.find? (fun p => p.1 = kind) with
        | some _ => kinds.map (fun p => if p.1 = kind then (p.1, p.2 + 1) else p)
        | none => (kind, 1) :: kinds
      loop h (n + 1) (ok + 1) bad malformed first kinds
    | some (_, false) =>
      loop h (n + 1) ok (bad + 1) malformed (if first.length < 10 then (n + 1) :: first else first) kinds

def main : IO Unit := do
  let h ← IO.getStdin
  loop h 0 0 0 0 [] []

#print axioms Tantalus.Checker.move_sound
#print axioms Tantalus.Checker.shadow_sound
#print axioms Tantalus.Checker.real_sound
#print axioms Tantalus.Checker.both_sound
#print axioms Tantalus.Checker.reroute_sound
