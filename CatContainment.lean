module

public import Mathlib.Data.Nat.Basic

@[expose] public section

namespace HammingCat

abbrev Support (w : ℕ) := Fin w → Bool

def AtMostOne {w : ℕ} (x : Support w) : Prop :=
  ∀ i j, x i = true → x j = true → i = j

def AdjacentPass {w : ℕ} (x : Support w) : Prop :=
  ∀ i j, i.val + 1 = j.val → x i = x j

theorem accepted_constant {w : ℕ} {x : Support w} (pass : AdjacentPass x)
    {i j : Fin w} : x i = x j := by
  have fromZero (k : ℕ) : ∀ hk : k < w, ∀ h0 : 0 < w,
      x ⟨k, hk⟩ = x ⟨0, h0⟩ := by
    induction k with
    | zero => intros; rfl
    | succ k ih =>
        intro hk h0
        have hk' : k < w := Nat.lt_trans (Nat.lt_succ_self k) hk
        exact (pass ⟨k, hk'⟩ ⟨k+1, hk⟩ rfl).symm.trans (ih hk' h0)
  have h0 := Nat.zero_lt_of_lt i.isLt
  exact (fromZero i.val i.isLt h0).trans (fromZero j.val j.isLt h0).symm

/-- Removing all-X is valid in the ideal cat stabilizer quotient. This theorem
    checks the Boolean support calculation, not quantum-state semantics. -/
theorem prep_contained {w : ℕ} {x : Support w} (pass : AdjacentPass x) :
    ∃ g : Bool, ∀ i, Bool.xor (x i) g = false := by
  by_cases hw : 0 < w
  · refine ⟨x ⟨0, hw⟩, ?_⟩
    intro i
    rw [accepted_constant pass (i := i) (j := ⟨0, hw⟩)]
    cases x ⟨0, hw⟩ <;> rfl
  · refine ⟨false, ?_⟩
    intro i
    exact (hw (Nat.zero_lt_of_lt i.isLt)).elim

/-- CNOT updates target X by XOR with control X. Every verification gate has
    a cat control and an ancillary target. Its first state component is the
    entire cat-support vector. -/
def verifier {w t : ℕ} (ctrl : Fin w) (tgt : Fin t)
    (state : Support w × Support t) : Support w × Support t :=
  (state.1, fun j => if j = tgt then Bool.xor (state.1 ctrl) (state.2 j) else state.2 j)

theorem verifier_cat_invariant {w t : ℕ}
    (gates : List (Fin w × Fin t)) (state : Support w × Support t) :
    (gates.foldl (fun s (c, v) => verifier c v s) state).1 = state.1 := by
  induction gates generalizing state with
  | nil => rfl
  | cons g gs ih =>
      cases g with
      | mk c v =>
          simp only [List.foldl_cons]
          rw [ih]
          rfl

/-- With one verifier fault, a cat-control support bit may appear at one
    index. No later verification gate increases the cat X support. -/
theorem verifier_contained {w t : ℕ} (gates : List (Fin w × Fin t))
    (cat : Support w) (anc : Support t) (one : AtMostOne cat) :
    AtMostOne (gates.foldl (fun s (c, v) => verifier c v s) (cat, anc)).1 := by
  rw [verifier_cat_invariant]
  exact one

/-- Distinct cat controls couple to distinct data sites. The propagated
    support is contained in the image of the cat support under this coupling. -/
theorem transversal_contained {w n : ℕ} (couple : Fin w → Fin n)
    {cat : Support w} (one : AtMostOne cat) :
    ∀ a b, (∃ i, cat i = true ∧ couple i = a) →
      (∃ j, cat j = true ∧ couple j = b) → a = b := by
  rintro a b ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
  rw [one i j hi hj]

end HammingCat

#print axioms HammingCat.prep_contained
#print axioms HammingCat.verifier_contained
#print axioms HammingCat.transversal_contained
