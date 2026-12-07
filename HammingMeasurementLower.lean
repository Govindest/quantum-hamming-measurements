module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

namespace MathLab.HammingMeasurement

abbrev V (r : ℕ) := Fin r → ZMod 2

def syndrome {r : ℕ} (a : V r) (i : Fin 3) : V r × V r :=
  if i = 0 then (a, 0) else if i = 1 then (0, a) else (a, a)

private theorem characteristicTwo {r : ℕ} (a : V r) : a + a = 0 := by
  funext k
  change a k + a k = 0
  exact (show ∀ x : ZMod 2, x + x = 0 by decide) (a k)

private theorem two_labels {r : ℕ} (hr : 2 ≤ r) (a : V r) (ha : a ≠ 0) :
    ∃ b c : V r, b ≠ 0 ∧ c ≠ 0 ∧ b ≠ c ∧ b + c = a := by
  classical
  have hc : 2 < Fintype.card (V r) := by
    simp only [V, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have h : (2 : ℕ)^2 ≤ 2^r := Nat.pow_le_pow_right (by decide) hr
    omega
  have hb : ∃ b : V r, b ≠ 0 ∧ b ≠ a := by
    by_contra absent
    have covers : (Finset.univ : Finset (V r)) ⊆ {0, a} := by
      intro b _
      by_contra outside
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at outside
      exact absent ⟨b, outside⟩
    have hcount := Finset.card_le_card covers
    rw [Finset.card_univ, Finset.card_pair (Ne.symm ha)] at hcount
    exact (not_le_of_gt hc) hcount
  obtain ⟨b, hb, hba⟩ := hb
  refine ⟨b, a+b, hb, ?_, ?_, ?_⟩
  · intro e
    apply hba
    calc
      b = b + 0 := (add_zero _).symm
      _ = b + (a+b) := congrArg (b + ·) e.symm
      _ = a := by rw [add_left_comm, characteristicTwo, add_zero]
  · intro e
    apply ha
    exact (add_right_cancel (by simpa only [zero_add] using e.symm : a+b = 0+b))
  · rw [add_left_comm, characteristicTwo, add_zero]

def sharesPauliComponent (i j : Fin 3) : Prop :=
  (i ≠ 1 ∧ j ≠ 1) ∨ (i ≠ 0 ∧ j ≠ 0)

/-- Two distinct error sites can realize any nonzero syndrome difference while
both contributing to the X component or both contributing to the Z component. -/
theorem different_qubit_pair_common_component {r : ℕ} (hr : 2 ≤ r)
    (w : V r × V r) (hw : w ≠ 0) :
    ∃ a b : V r, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ ∃ i j : Fin 3,
      sharesPauliComponent i j ∧ syndrome a i + syndrome b j = w := by
  obtain ⟨u, v⟩ := w
  by_cases hu : u = 0
  · subst u
    have hv : v ≠ 0 := fun e => hw (Prod.ext rfl e)
    obtain ⟨a,b,ha,hb,hab,h⟩ := two_labels hr v hv
    exact ⟨a,b,ha,hb,hab,1,1,by unfold sharesPauliComponent; decide,by simp [syndrome, Prod.mk_add_mk, h]⟩
  by_cases hv : v = 0
  · subst v
    obtain ⟨a,b,ha,hb,hab,h⟩ := two_labels hr u hu
    exact ⟨a,b,ha,hb,hab,0,0,by unfold sharesPauliComponent; decide,by simp [syndrome, Prod.mk_add_mk, h]⟩
  by_cases h : u = v
  · subst v
    obtain ⟨a,b,ha,hb,hab,h⟩ := two_labels hr u hu
    exact ⟨a,b,ha,hb,hab,2,2,by unfold sharesPauliComponent; decide,by simp [syndrome, Prod.mk_add_mk, h]⟩
  · have hsum : u + v ≠ 0 := by
      intro hz
      apply h
      apply add_right_cancel (b := v)
      simpa [characteristicTwo] using hz
    have hlabel : u + v ≠ v := by
      intro heq
      apply hu
      exact add_right_cancel (by simpa only [zero_add] using heq : u + v = 0 + v)
    refine ⟨u+v,v,hsum,hv,hlabel,0,2,by unfold sharesPauliComponent; decide,?_⟩
    simp [syndrome, Prod.mk_add_mk, add_assoc, characteristicTwo]

/-- Every nonzero syndrome difference is realized by errors on two different qubits. -/
theorem different_qubit_pair {r : ℕ} (hr : 2 ≤ r) (w : V r × V r) (hw : w ≠ 0) :
    ∃ a b : V r, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ ∃ i j : Fin 3,
      syndrome a i + syndrome b j = w := by
  obtain ⟨a,b,ha,hb,hab,i,j,_,heq⟩ := different_qubit_pair_common_component hr w hw
  exact ⟨a,b,ha,hb,hab,i,j,heq⟩

abbrev Readout (m : ℕ) := ZMod 2 × (Fin m → ZMod 2)

/-- Distinguish clean input errors and errors immediately after the first measurement. -/
def sourceFaultConstraint {r m : ℕ} (record : (V r × V r) →+ Readout m) : Prop :=
  ∀ a b : V r, a ≠ 0 → b ≠ 0 → a ≠ b → ∀ i j : Fin 3,
    record (syndrome a i) ≠ record (syndrome b j) ∧
      (0, (record (syndrome a i)).2) ≠ record (syndrome b j)

def cssFaultConstraint {r m : ℕ} (record : (V r × V r) →+ Readout m) : Prop :=
  ∀ a b : V r, a ≠ 0 → b ≠ 0 → a ≠ b → ∀ i j : Fin 3,
    sharesPauliComponent i j →
    record (syndrome a i) ≠ record (syndrome b j) ∧
      (0, (record (syndrome a i)).2) ≠ record (syndrome b j)

theorem css_suffix_injective {r m : ℕ} (hr : 2 ≤ r)
    (record : (V r × V r) →+ Readout m) (h : cssFaultConstraint record) :
    Function.Injective (fun x => (record x).2) := by
  intro x y hxy
  change (record x).2 = (record y).2 at hxy
  by_contra hx
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hx
  obtain ⟨a,b,ha,hb,hab,i,j,hshared,hs⟩ := different_qubit_pair_common_component hr (x-y) hsub
  have hsum : (record (syndrome a i)).2 + (record (syndrome b j)).2 = 0 := by
    rw [← Prod.snd_add, ← map_add, hs, map_sub, Prod.snd_sub, hxy, sub_self]
  have ht : (record (syndrome a i)).2 = (record (syndrome b j)).2 := by
    have hzero : ∀ t : Fin m, (record (syndrome a i)).2 t + (record (syndrome b j)).2 t = 0 :=
      fun t => congrFun hsum t
    funext t
    exact (show ∀ x y : ZMod 2, x + y = 0 → x = y by decide) _ _ (hzero t)
  by_cases he : (record (syndrome a i)).1 = (record (syndrome b j)).1
  · exact (h a b ha hb hab i j hshared).1 (Prod.ext he ht)
  by_cases hzero : (record (syndrome b j)).1 = 0
  · exact (h a b ha hb hab i j hshared).2 (Prod.ext hzero.symm ht)
  · have ha0 : (record (syndrome a i)).1 = 0 :=
      (show ∀ x y : ZMod 2, x ≠ y → y ≠ 0 → x = 0 by decide) _ _ he hzero
    have hshared' : sharesPauliComponent j i := by
      rcases hshared with hX | hZ
      · exact Or.inl hX.symm
      · exact Or.inr hZ.symm
    exact (h b a hb ha hab.symm j i hshared').2 (Prod.ext ha0.symm ht.symm)

theorem suffix_injective {r m : ℕ} (hr : 2 ≤ r)
    (record : (V r × V r) →+ Readout m) (h : sourceFaultConstraint record) :
    Function.Injective (fun x => (record x).2) :=
  css_suffix_injective hr record (fun a b ha hb hab i j _ => h a b ha hb hab i j)

/-- `m` is the number of measurements after the first. -/
theorem css_lower_bound {r m : ℕ} (hr : 2 ≤ r)
    (record : (V r × V r) →+ Readout m) (h : cssFaultConstraint record) :
    2 * r + 1 ≤ m + 1 := by
  have hcard := Fintype.card_le_of_injective _ (css_suffix_injective hr record h)
  simp only [V, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    ← pow_add] at hcard
  have hle : r+r ≤ m := (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hcard
  omega

theorem lower_bound {r m : ℕ} (hr : 2 ≤ r)
    (record : (V r × V r) →+ Readout m) (h : sourceFaultConstraint record) :
    2 * r + 1 ≤ m + 1 :=
  css_lower_bound hr record (fun a b ha hb hab i j _ => h a b ha hb hab i j)

#print axioms css_lower_bound
#print axioms lower_bound

end MathLab.HammingMeasurement
