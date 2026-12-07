module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

namespace MathLab.HammingMeasurement.Uniform

/-- Readout bits in chronological head, middle block, and tail order. -/
structure Word (n : Nat) where
  head : Fin 2 → Bool
  middle : Fin n → Bool
  tail : Fin 2 → Bool

/-- Earlier bits are zero, the cut bit is free, and later bits match. -/
def AtCut {n : Nat} (k : Fin n) (input fault : Fin n → Bool) : Prop :=
  (∀ i, i < k → input i = false) ∧ (∀ i, k < i → input i = fault i)

inductive Compatible {n : Nat} (input fault : Word n) : Prop
  | head (k : Fin 2) (h : AtCut k input.head fault.head)
      (m : input.middle = fault.middle) (t : input.tail = fault.tail)
  | middle (k : Fin n) (h : input.head = fun _ => false)
      (m : AtCut k input.middle fault.middle) (t : input.tail = fault.tail)
  | tail (k : Fin 2) (h : input.head = fun _ => false)
      (m : input.middle = fun _ => false) (t : AtCut k input.tail fault.tail)

/-- The safe-label condition includes a zero fault label, which accounts for
isolated measurement-bit faults. -/
def Safe {Label : Type*} [Zero Label] {n : Nat}
    (readout : Label → Fin 3 → Word n) : Prop :=
  ∀ a b p q, Compatible (readout a p) (readout b q) → a = 0 ∨ a = b

def glued {Outside Inside : Type*} {n : Nat}
    (outer : Outside → Fin 3 → Word 1) (inner : Inside → Fin 3 → Fin n → Bool)
    (encode : Bool → (Fin n → Bool) → (Fin n → Bool)) :
    Outside × Inside → Fin 3 → Word n := fun a p =>
  ⟨(outer a.1 p).head, encode ((outer a.1 p).middle 0) (inner a.2 p),
    (outer a.1 p).tail⟩

def flipAt {n : Nat} (pivot : Fin n) (word : Fin n → Bool) : Fin n → Bool :=
  fun i => if i = pivot then !word i else word i

def coupleCenter {n : Nat} (pivot : Fin n) (bit : Bool) (word : Fin n → Bool) :
    Fin n → Bool := if bit then flipAt pivot word else word

theorem flipAt_involutive {n : Nat} (pivot : Fin n) (word : Fin n → Bool) :
    flipAt pivot (flipAt pivot word) = word := by
  funext i
  by_cases h : i = pivot <;> simp [flipAt, h]

/-- A parity check which vanishes on two inner readouts and flips on the
pivot determines the added center bit before recovering the inner readout. -/
theorem decodeCoupling {n : Nat} (pivot : Fin n) (parity : (Fin n → Bool) → Bool)
    (flips : ∀ word, parity (flipAt pivot word) = !parity word)
    (m m' : Bool) (w w' : Fin n → Bool) (zero : parity w = false)
    (zero' : parity w' = false) (h : coupleCenter pivot m w = coupleCenter pivot m' w') :
    m = m' ∧ w = w' := by
  cases m <;> cases m'
  · exact ⟨rfl, h⟩
  · have hp := congrArg parity h
    simp [coupleCenter, flips, zero, zero'] at hp
  · have hp := congrArg parity h
    simp [coupleCenter, flips, zero, zero'] at hp
  · have h' := congrArg (flipAt pivot) h
    exact ⟨rfl, by simpa [coupleCenter, flipAt_involutive] using h'⟩

/-- Replacing the outer center by the inner readout preserves the entire
abstract joint-bit safety predicate when the mixed encoding is injective. -/
theorem safe_glued {Outside Inside : Type*} [Zero Outside] [Zero Inside] {n : Nat}
    (outer : Outside → Fin 3 → Word 1) (inner : Inside → Fin 3 → Fin n → Bool)
    (encode : Bool → (Fin n → Bool) → (Fin n → Bool))
    (headZero : ∀ a p, (outer a p).head = (fun _ => false) → a = 0)
    (tailZero : ∀ a p, (outer a p).tail = (fun _ => false) → a = 0)
    (outerZero : ∀ p, outer 0 p = ⟨fun _ => false, fun _ => false, fun _ => false⟩)
    (innerZero : ∀ p, inner 0 p = fun _ => false)
    (innerLabel : ∀ x y p q, inner x p = inner y q → x = y)
    (outerSafe : Safe outer)
    (innerSafe : ∀ x y p q k, AtCut k (inner x p) (inner y q) → x = 0 ∨ x = y)
    (decode : ∀ m m' x y p q, encode m (inner x p) = encode m' (inner y q) →
      m = m' ∧ inner x p = inner y q)
    (encodeFalse : ∀ w, encode false w = w) : Safe (glued outer inner encode) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ p q fault
  cases fault with
  | head k h m t =>
      obtain ⟨middleEq, innerEq⟩ := decode _ _ x y p q m
      have mEq : (outer a p).middle = (outer b q).middle := by
        funext i
        have hi : i = 0 := Fin.eq_zero i
        simpa [hi] using middleEq
      have outEq : a = b := by
        rcases outerSafe a b p q (.head k h mEq t) with hz | he
        · subst a
          change (outer 0 p).tail = (outer b q).tail at t
          rw [outerZero] at t
          exact (tailZero b q t.symm).symm
        · exact he
      exact Or.inr (Prod.ext outEq (innerLabel x y p q innerEq))
  | middle k h m t =>
      have ha : a = 0 := headZero a p h
      subst a
      change (outer 0 p).tail = (outer b q).tail at t
      rw [outerZero] at t
      have hb : b = 0 := tailZero b q t.symm
      subst b
      change AtCut k (encode ((outer 0 p).middle 0) (inner x p))
        (encode ((outer 0 q).middle 0) (inner y q)) at m
      simp only [outerZero, encodeFalse] at m
      rcases innerSafe x y p q k m with hz | he
      · exact Or.inl (Prod.ext rfl hz)
      · exact Or.inr (Prod.ext rfl he)
  | tail k h m t =>
      have ha : a = 0 := headZero a p h
      subst a
      change encode ((outer 0 p).middle 0) (inner x p) = (fun _ => false) at m
      simp only [outerZero, encodeFalse] at m
      exact Or.inl (Prod.ext rfl (innerLabel x 0 p p (m.trans (innerZero p).symm)))

#print axioms safe_glued
#print axioms decodeCoupling

/-- The full output words of the five-row rank-two gadget. -/
def outerBits (a : Fin 4) (p : Fin 3) : Nat :=
  if a = 0 then 0 else
    if a = 1 then if p = 0 then 30 else if p = 1 then 9 else 23
    else if a = 2 then if p = 0 then 11 else if p = 1 then 18 else 25
    else if p = 0 then 21 else if p = 1 then 27 else 14

def balancedOuter (a : Fin 4) (p : Fin 3) : Word 1 :=
  ⟨fun i => (outerBits a p).testBit i,
   fun _ => (outerBits a p).testBit 2,
   fun i => (outerBits a p).testBit (i + 3)⟩

def outerMask (i : Fin 5) : Nat :=
  if i = 0 then 6 else if i = 1 then 11 else if i = 2 then 1 else if i = 3 then 7 else 9

def outerSyndrome (a : Fin 4) (p : Fin 3) : Nat :=
  if p = 0 then a.val else if p = 1 then 4*a.val else 5*a.val

theorem outerMasksMatchTable : ∀ a p (i : Fin 5), (outerBits a p).testBit i =
    (List.range 4).foldl (fun v k => xor v
      ((outerMask i).testBit k && (outerSyndrome a p).testBit k)) false := by
  unfold outerBits outerMask outerSyndrome
  decide +kernel

theorem balancedHeadZero : ∀ a p,
    (balancedOuter a p).head = (fun _ => false) → a = 0 := by
  unfold balancedOuter outerBits
  decide +kernel

theorem balancedTailZero : ∀ a p,
    (balancedOuter a p).tail = (fun _ => false) → a = 0 := by
  unfold balancedOuter outerBits
  decide +kernel

theorem balancedOuterZero : ∀ p,
    balancedOuter 0 p = ⟨fun _ => false, fun _ => false, fun _ => false⟩ := by
  intro p
  simp [balancedOuter, outerBits]

private theorem balancedSafeHead : ∀ (a b : Fin 4) p q k,
    AtCut k (balancedOuter a p).head (balancedOuter b q).head →
    (balancedOuter a p).middle = (balancedOuter b q).middle →
    (balancedOuter a p).tail = (balancedOuter b q).tail → a = 0 ∨ a = b := by
  unfold AtCut balancedOuter outerBits
  decide +kernel

private theorem balancedSafeMiddle : ∀ (a b : Fin 4) p q,
    (balancedOuter a p).head = (fun _ => false) →
    (balancedOuter a p).tail = (balancedOuter b q).tail → a = 0 ∨ a = b := by
  intro a _ p _ h _
  exact Or.inl (balancedHeadZero a p h)

/-- All cuts and both arbitrary cut-bit values of the rank-two gadget. -/
theorem balancedOuterSafe : Safe balancedOuter := by
  intro a b p q h
  cases h with
  | head k h m t => exact balancedSafeHead a b p q k h m t
  | middle k h m t => exact balancedSafeMiddle a b p q h t
  | tail k h m t => exact Or.inl (balancedHeadZero a p h)

theorem outerFullRank : ∀ a b : Fin 16,
    (∀ i : Fin 5, (List.range 4).foldl (fun v k => xor v
        ((outerMask i).testBit k && a.val.testBit k)) false =
      (List.range 4).foldl (fun v k => xor v
        ((outerMask i).testBit k && b.val.testBit k)) false) → a = b := by
  unfold outerMask
  decide +kernel

/-- The exact five-row outer gadget glues to any safe inner readout with
the indicated parity check. -/
theorem balancedGluing {Inside : Type*} [Zero Inside] {n : Nat}
    (inner : Inside → Fin 3 → Fin n → Bool)
    (pivot : Fin n) (parity : (Fin n → Bool) → Bool)
    (flips : ∀ word, parity (flipAt pivot word) = !parity word)
    (annihilates : ∀ x p, parity (inner x p) = false)
    (innerZero : ∀ p, inner 0 p = fun _ => false)
    (innerLabel : ∀ x y p q, inner x p = inner y q → x = y)
    (innerSafe : ∀ x y p q k, AtCut k (inner x p) (inner y q) → x = 0 ∨ x = y) :
    Safe (glued balancedOuter inner (coupleCenter pivot)) :=
  safe_glued balancedOuter inner (coupleCenter pivot) balancedHeadZero balancedTailZero
    balancedOuterZero innerZero innerLabel balancedOuterSafe innerSafe
    (fun m m' x y p q h => decodeCoupling pivot parity flips m m' _ _
      (annihilates x p) (annihilates y q) h) (fun _ => rfl)

#print axioms balancedHeadZero
#print axioms balancedTailZero
#print axioms balancedOuterSafe
#print axioms outerMasksMatchTable
#print axioms outerFullRank
#print axioms balancedGluing

abbrev BinaryWord (n : Nat) := Fin n → ZMod 2

/-- A readout word longer than its full input syndrome has a word outside
the image, usable to carry the old center bit in the glued block. -/
theorem exists_word_outside {n : Nat} (record : BinaryWord n →+ BinaryWord (n + 1)) :
    ∃ c, c ∉ Set.range record := by
  by_contra hn
  have surj : Function.Surjective record := by
    intro word
    by_contra missing
    exact hn ⟨word, missing⟩
  have sizes := Fintype.card_le_of_surjective _ surj
  simp only [BinaryWord, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_succ] at sizes
  have positive : 0 < (2 : Nat)^n := Nat.pow_pos (by decide)
  omega

theorem additiveBlockInjective {Inputs Words : Type*} [AddCommGroup Inputs] [AddCommGroup Words]
    (record : Inputs →+ Words) (injective : Function.Injective record)
    (extra : Words) (outside : extra ∉ Set.range record) :
    Function.Injective (fun pair : Inputs × Bool => record pair.1 + if pair.2 then extra else 0) := by
  rintro ⟨a, bit⟩ ⟨b, bit'⟩ h
  cases bit <;> cases bit'
  · exact Prod.ext (injective (by simpa using h)) rfl
  · exfalso
    apply outside
    refine ⟨a-b, ?_⟩
    have heq : record a = record b + extra := by simpa using h
    rw [map_sub, heq]
    abel
  · exfalso
    apply outside
    refine ⟨b-a, ?_⟩
    have heq : record a + extra = record b := by simpa using h
    rw [map_sub, ← heq]
    abel
  · exact Prod.ext (injective (add_right_cancel h)) rfl

#print axioms exists_word_outside
#print axioms additiveBlockInjective

end MathLab.HammingMeasurement.Uniform
