module

public import HammingUniformTheorem
public import HammingMeasurementLower

@[expose] public section

namespace MathLab.HammingMeasurement.Uniform

def splitReadout {r m : Nat} (record : Syndrome r →+ BinaryWord (m+1)) :
    Syndrome r →+ MathLab.HammingMeasurement.Readout m where
  toFun x := (record x 0, fun i => record x i.succ)
  map_zero' := by
    rw [map_zero]
    rfl
  map_add' a b := by
    rw [map_add]
    rfl

theorem abstractSourceFaultConstraint {r m : Nat} (record : Syndrome r →+ BinaryWord (m+1))
    (safe : JointSafe record) :
    MathLab.HammingMeasurement.sourceFaultConstraint (splitReadout record) := by
  intro a b ha hb hab p q
  have separated : (splitReadout record (pauli a p)).2 ≠ (splitReadout record (pauli b q)).2 := by
    intro equal
    have firstCut : AtCut 0 (readout record a p) (readout record b q) := by
      constructor
      · intro i hi
        exact (not_lt_of_ge (Fin.zero_le i) hi).elim
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact fun hi => (lt_irrefl _ hi).elim
        · intro j _
          exact congrArg bit (congrFun equal j)
    exact (safe a b p q 0 firstCut).elim ha hab
  constructor <;> intro collision <;> apply separated
  · exact congrArg Prod.snd collision
  · have h := congrArg (fun x : MathLab.HammingMeasurement.Readout m => x.2) collision
    exact h

theorem jointSafeFullRank {r m : Nat} (hr : 2 ≤ r)
    (record : Syndrome r →+ BinaryWord (m+1)) (safe : JointSafe record) :
    Function.Injective record := by
  intro a b h
  apply MathLab.HammingMeasurement.suffix_injective hr (splitReadout record)
    (abstractSourceFaultConstraint record safe)
  exact congrArg (fun x : BinaryWord (m+1) => fun i : Fin m => x i.succ) h

/-- Full-rank records recover both the nonzero data label and Pauli type. -/
theorem cleanPauliUnique {r n : Nat} (record : Syndrome r →+ BinaryWord n)
    (injective : Function.Injective record) (a b : BinaryWord r) (ha : a ≠ 0)
    (p q : Fin 3) (h : readout record a p = readout record b q) : a = b ∧ p = q := by
  have same : pauli a p = pauli b q :=
    injective (funext fun i => bitInjective (congrFun h i))
  have casesThree : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide +kernel
  rcases casesThree p with rfl | rfl | rfl <;> rcases casesThree q with rfl | rfl | rfl <;>
    simp_all [pauli]

def HasSchedule (r n : Nat) : Prop :=
  ∃ record : Syndrome r →+ BinaryWord n, Function.Injective record ∧ JointSafe record

theorem scheduleLower {r n : Nat} (hr : 2 ≤ r) (schedule : HasSchedule r n) : 2*r+1 ≤ n := by
  obtain ⟨record, injective, safe⟩ := schedule
  cases n with
  | zero =>
      have sizes := Fintype.card_le_of_injective _ injective
      simp only [Syndrome, BinaryWord, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        ZMod.card, ← pow_add, pow_zero] at sizes
      have hpos : (2 : Nat)^1 ≤ 2^(r+r) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  | succ m =>
      exact MathLab.HammingMeasurement.lower_bound hr (splitReadout record)
        (abstractSourceFaultConstraint record safe)

/-- Exact optimality for full-rank ordered linear readouts in the abstract
single-data-fault, simultaneous-arbitrary-bit model, with all cuts included. -/
theorem simultaneousBitOptimality {r : Nat} (hr : 3 ≤ r) :
    HasSchedule r (2*r+1) ∧ ∀ n, HasSchedule r n → 2*r+1 ≤ n :=
  ⟨sharpUniform (by omega), fun _ => scheduleLower (by omega)⟩

#print axioms simultaneousBitOptimality
#print axioms jointSafeFullRank
#print axioms cleanPauliUnique

end MathLab.HammingMeasurement.Uniform
