module

public import HammingUniformGluing
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace MathLab.HammingMeasurement.Uniform

abbrev Syndrome (r : Nat) := BinaryWord r × BinaryWord r

def pauli {r : Nat} (a : BinaryWord r) (p : Fin 3) : Syndrome r :=
  if p = 0 then (a, 0) else if p = 1 then (0, a) else (a, a)

def bit (x : ZMod 2) : Bool := decide (x ≠ 0)

theorem bitInjective : Function.Injective bit := by
  change ∀ x y : ZMod 2, decide (x ≠ 0) = decide (y ≠ 0) → x = y
  decide +kernel

@[simp] theorem bitZero : bit 0 = false := rfl

def readout {r n : Nat} (record : Syndrome r →+ BinaryWord n)
    (a : BinaryWord r) (p : Fin 3) : Fin n → Bool := fun i =>
  bit (record (pauli a p) i)

/-- This includes zero fault labels, hence measurement-only bit faults. -/
def JointSafe {r n : Nat} (record : Syndrome r →+ BinaryWord n) : Prop :=
  ∀ a b p q k, AtCut k (readout record a p) (readout record b q) → a = 0 ∨ a = b

def byMasks {r n : Nat} (masks : Fin n → Nat) : Syndrome r →+ BinaryWord n where
  toFun pair i := (∑ j : Fin r, ((masks i).testBit j).toNat • pair.1 j) +
    (∑ j : Fin r, ((masks i).testBit (r + j)).toNat • pair.2 j)
  map_zero' := by ext i; simp
  map_add' a b := by
    ext i
    simp [Finset.sum_add_distrib]
    abel

def splitLabel {r : Nat} (a : BinaryWord (2+r)) : BinaryWord 2 × BinaryWord r :=
  (fun i => a (Fin.castAdd r i), fun i => a (Fin.natAdd 2 i))

theorem splitLabelInjective {r : Nat} : Function.Injective (@splitLabel r) := by
  intro a b h
  funext i
  refine Fin.addCases ?_ ?_ i
  · exact congrFun (congrArg Prod.fst h)
  · exact congrFun (congrArg Prod.snd h)

@[simp] theorem splitLabelZero {r : Nat} : splitLabel (0 : BinaryWord (2+r)) = 0 := rfl

def outerPart {r : Nat} : Syndrome (2+r) →+ Syndrome 2 :=
  { toFun := fun s => ((splitLabel s.1).1, (splitLabel s.2).1)
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

def innerPart {r : Nat} : Syndrome (2+r) →+ Syndrome r :=
  { toFun := fun s => ((splitLabel s.1).2, (splitLabel s.2).2)
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

@[simp] theorem outerPartPauli {r : Nat} (a : BinaryWord (2+r)) (p : Fin 3) :
    outerPart (pauli a p) = pauli (splitLabel a).1 p := by
  unfold pauli
  split <;> rename_i h
  · rfl
  · split <;> rfl

@[simp] theorem innerPartPauli {r : Nat} (a : BinaryWord (2+r)) (p : Fin 3) :
    innerPart (pauli a p) = pauli (splitLabel a).2 p := by
  unfold pauli
  split <;> rename_i h
  · rfl
  · split <;> rfl

def labelIndex (a : BinaryWord 2) : Fin 4 :=
  ⟨(a 0).val + 2*(a 1).val, by
    have := ZMod.val_lt (a 0)
    have := ZMod.val_lt (a 1)
    omega⟩

theorem labelIndexInjective : Function.Injective labelIndex := by
  change ∀ a b, labelIndex a = labelIndex b → a = b
  unfold labelIndex
  decide +kernel

@[simp] theorem labelIndexZero : labelIndex 0 = 0 := rfl

def outerMap : Syndrome 2 →+ BinaryWord 5 := byMasks outerMask

theorem outerMapInjective : Function.Injective outerMap := by
  change ∀ a b, outerMap a = outerMap b → a = b
  unfold outerMap byMasks outerMask
  decide +kernel

theorem outerMapTable : ∀ a p i, readout outerMap a p i = (outerBits (labelIndex a) p).testBit i := by
  unfold readout outerMap byMasks pauli bit outerMask outerBits labelIndex
  decide +kernel

def flatten {n : Nat} (w : Word n) : Fin (2 + (n+2)) → Bool :=
  Fin.append w.head (Fin.append w.middle w.tail)

theorem compatible_flatten {n : Nat} (input fault : Word n) (k : Fin (2+(n+2))) :
    AtCut k (flatten input) (flatten fault) → Compatible input fault := by
  refine Fin.addCases ?_ ?_ k
  · intro cut h
    refine .head cut ⟨?_, ?_⟩ ?_ ?_
    · intro i hi
      simpa [flatten] using h.1 (Fin.castAdd (n+2) i) (by simp only [Fin.lt_def, Fin.val_castAdd] at hi ⊢; omega)
    · intro i hi
      simpa [flatten] using h.2 (Fin.castAdd (n+2) i) (by simp only [Fin.lt_def, Fin.val_castAdd] at hi ⊢; omega)
    · funext i
      simpa [flatten] using h.2 (Fin.natAdd 2 (Fin.castAdd 2 i)) (by
        simp [Fin.lt_def]; omega)
    · funext i
      simpa [flatten] using h.2 (Fin.natAdd 2 (Fin.natAdd n i)) (by
        simp [Fin.lt_def]; omega)
  · intro next
    refine Fin.addCases ?_ ?_ next
    · intro cut h
      refine .middle cut ?_ ⟨?_, ?_⟩ ?_
      · funext i
        simpa [flatten] using h.1 (Fin.castAdd (n+2) i) (by
          simp [Fin.lt_def]; omega)
      · intro i hi
        simpa [flatten] using h.1 (Fin.natAdd 2 (Fin.castAdd 2 i)) (by simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hi ⊢; omega)
      · intro i hi
        simpa [flatten] using h.2 (Fin.natAdd 2 (Fin.castAdd 2 i)) (by simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hi ⊢; omega)
      · funext i
        simpa [flatten] using h.2 (Fin.natAdd 2 (Fin.natAdd n i)) (by
          simp [Fin.lt_def]; omega)
    · intro cut h
      refine .tail cut ?_ ?_ ⟨?_, ?_⟩
      · funext i
        simpa [flatten] using h.1 (Fin.castAdd (n+2) i) (by
          simp [Fin.lt_def]; omega)
      · funext i
        simpa [flatten] using h.1 (Fin.natAdd 2 (Fin.castAdd 2 i)) (by
          simp [Fin.lt_def]; omega)
      · intro i hi
        simpa [flatten] using h.1 (Fin.natAdd 2 (Fin.natAdd n i)) (by simp only [Fin.lt_def, Fin.val_natAdd] at hi ⊢; omega)
      · intro i hi
        simpa [flatten] using h.2 (Fin.natAdd 2 (Fin.natAdd n i)) (by simp only [Fin.lt_def, Fin.val_natAdd] at hi ⊢; omega)

def pull {S : Type*} [AddMonoid S] {n m : Nat} (f : Fin n → Fin m)
    (map : S →+ BinaryWord m) : S →+ BinaryWord n where
  toFun s i := map s (f i)
  map_zero' := by funext i; simp
  map_add' a b := by funext i; simp

def appendMaps {S : Type*} [AddMonoid S] {n m : Nat}
    (a : S →+ BinaryWord n) (b : S →+ BinaryWord m) : S →+ BinaryWord (n+m) where
  toFun s := Fin.append (a s) (b s)
  map_zero' := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  map_add' x y := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp

def outerOn {r : Nat} : Syndrome (2+r) →+ BinaryWord 5 := outerMap.comp outerPart

def centerOn {r n : Nat} (inner : Syndrome r →+ BinaryWord n) (extra : BinaryWord n) :
    Syndrome (2+r) →+ BinaryWord n where
  toFun s i := inner (innerPart s) i + outerOn s 2 * extra i
  map_zero' := by funext i; simp
  map_add' a b := by
    funext i
    simp [add_mul]
    abel

def gluedMap {r n : Nat} (inner : Syndrome r →+ BinaryWord n) (extra : BinaryWord n) :
    Syndrome (2+r) →+ BinaryWord (2+(n+2)) :=
  appendMaps (pull (Fin.castAdd 3) outerOn)
    (appendMaps (centerOn inner extra) (pull (Fin.natAdd 3) outerOn))

def value (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] theorem valueBit : ∀ x : ZMod 2, value (bit x) = x := by
  unfold value bit
  decide +kernel

def encodeWith {n : Nat} (extra : BinaryWord n) (b : Bool) (w : Fin n → Bool) : Fin n → Bool :=
  fun i => bit (value (w i) + value b * extra i)

@[simp] theorem bitValue : ∀ b : Bool, bit (value b) = b := by decide +kernel

theorem encodeWithFalse {n : Nat} (extra : BinaryWord n) (w : Fin n → Bool) :
    encodeWith extra false w = w := by funext i; simp [encodeWith, show value false = 0 from rfl]

theorem value_mul {n : Nat} (extra : BinaryWord n) (b : Bool) :
    (fun i => value b * extra i) = (if b then extra else 0) := by
  cases b <;> (funext i; simp [value])

theorem innerLabelFromInjective {r n : Nat} (map : Syndrome r →+ BinaryWord n)
    (injective : Function.Injective map) (x y : BinaryWord r) (p q : Fin 3)
    (h : readout map x p = readout map y q) : x = y := by
  have hmaps : map (pauli x p) = map (pauli y q) :=
    funext fun i => bitInjective (congrFun h i)
  classical
  let labelOf : Syndrome r → BinaryWord r := fun s => if s.1 = 0 then s.2 else s.1
  have recover (a : BinaryWord r) (i : Fin 3) : labelOf (pauli a i) = a := by
    unfold pauli
    split
    · by_cases h : a = 0 <;> simp [labelOf, h]
    · split <;> simp [labelOf]
  simpa only [recover] using congrArg labelOf (injective hmaps)

theorem encodeWithDecode {r n : Nat} (inner : Syndrome r →+ BinaryWord n)
    (injective : Function.Injective inner) (extra : BinaryWord n)
    (outside : extra ∉ Set.range inner) (m m' : Bool) (x y : BinaryWord r) (p q : Fin 3)
    (h : encodeWith extra m (readout inner x p) = encodeWith extra m' (readout inner y q)) :
    m = m' ∧ readout inner x p = readout inner y q := by
  have heq : inner (pauli x p) + (if m then extra else 0) =
      inner (pauli y q) + (if m' then extra else 0) := by
    funext i
    have hi := bitInjective (congrFun h i)
    change inner (pauli x p) i + (if m then extra else 0) i =
      inner (pauli y q) i + (if m' then extra else 0) i
    rw [← congrFun (value_mul extra m) i, ← congrFun (value_mul extra m') i]
    simpa [encodeWith, readout] using hi
  have hp : (pauli x p, m) = (pauli y q, m') :=
    additiveBlockInjective inner injective extra outside heq
  have hs : pauli x p = pauli y q := congrArg Prod.fst hp
  exact ⟨congrArg Prod.snd hp, by unfold readout; rw [hs]⟩

theorem gluedReadoutFlatten {r n : Nat} (inner : Syndrome r →+ BinaryWord n)
    (extra : BinaryWord n) (x : BinaryWord (2+r)) (p : Fin 3) :
    readout (gluedMap inner extra) x p = flatten
      (glued balancedOuter (readout inner) (encodeWith extra)
        (labelIndex (splitLabel x).1, (splitLabel x).2) p) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [readout, gluedMap, appendMaps, pull, outerOn, flatten, glued, balancedOuter]
    exact outerMapTable _ _ _
  · intro rest
    refine Fin.addCases ?_ ?_ rest
    · intro j
      simp [readout, gluedMap, appendMaps, centerOn, outerOn, flatten, glued,
        balancedOuter, encodeWith]
      have hm : bit (outerMap (pauli (splitLabel x).1 p) 2) =
          (outerBits (labelIndex (splitLabel x).1) p).testBit 2 :=
        outerMapTable (splitLabel x).1 p (2 : Fin 5)
      rw [← hm, valueBit]
    · intro j
      simp [readout, gluedMap, appendMaps, pull, outerOn, flatten, glued, balancedOuter]
      simpa [readout, Nat.add_comm j.val 3] using outerMapTable (splitLabel x).1 p (Fin.natAdd 3 j)

theorem gluedJointSafe {r n : Nat} (inner : Syndrome r →+ BinaryWord n)
    (injective : Function.Injective inner) (safe : JointSafe inner)
    (extra : BinaryWord n) (outside : extra ∉ Set.range inner) :
    JointSafe (gluedMap inner extra) := by
  intro a b p q k h
  rw [gluedReadoutFlatten, gluedReadoutFlatten] at h
  have compatibility := compatible_flatten _ _ _ h
  have zeroReadout : ∀ t, readout inner 0 t = fun _ => false := by
    intro t
    funext i
    have hz : pauli (0 : BinaryWord r) t = 0 := by simp [pauli]
    simp [readout, hz]
  have gs := safe_glued balancedOuter (readout inner) (encodeWith extra)
    balancedHeadZero balancedTailZero balancedOuterZero zeroReadout
    (innerLabelFromInjective inner injective) balancedOuterSafe safe
    (encodeWithDecode inner injective extra outside) (encodeWithFalse extra)
  rcases gs _ _ p q compatibility with zero | equal
  · left
    apply splitLabelInjective
    change splitLabel a = 0
    have hz : (splitLabel a).2 = 0 := congrArg Prod.snd zero
    refine Prod.ext ?_ hz
    apply labelIndexInjective
    simpa using congrArg Prod.fst zero
  · right
    apply splitLabelInjective
    have he := congrArg (fun pair : Fin 4 × BinaryWord r => pair.2) equal
    have hf := congrArg (fun pair : Fin 4 × BinaryWord r => pair.1) equal
    exact Prod.ext (labelIndexInjective hf) he

theorem gluedInjective {r n : Nat} (inner : Syndrome r →+ BinaryWord n)
    (injective : Function.Injective inner) (extra : BinaryWord n)
    (outside : extra ∉ Set.range inner) : Function.Injective (gluedMap inner extra) := by
  intro s t h
  have hMid : centerOn inner extra s = centerOn inner extra t := by
    funext j
    simpa [gluedMap, appendMaps] using congrFun h (Fin.natAdd 2 (Fin.castAdd 2 j))
  have hInAndCenter : (innerPart s, bit (outerOn s 2)) = (innerPart t, bit (outerOn t 2)) := by
    apply additiveBlockInjective inner injective extra outside
    funext j
    have hj := congrFun hMid j
    change inner (innerPart s) j + (if bit (outerOn s 2) then extra else 0) j =
      inner (innerPart t) j + (if bit (outerOn t 2) then extra else 0) j
    rw [← congrFun (value_mul extra (bit (outerOn s 2))) j,
      ← congrFun (value_mul extra (bit (outerOn t 2))) j]
    simpa [centerOn] using hj
  have hIn : innerPart s = innerPart t := congrArg Prod.fst hInAndCenter
  have hCent : outerOn s 2 = outerOn t 2 :=
    bitInjective (congrArg Prod.snd hInAndCenter)
  have hOut : outerPart s = outerPart t := by
    apply outerMapInjective
    change outerOn s = outerOn t
    funext i
    refine Fin.addCases (m := 2) (n := 3) ?_ ?_ i
    · intro j
      simpa [gluedMap, appendMaps, pull] using congrFun h (Fin.castAdd (n+2) j)
    · intro rest
      refine Fin.addCases (m := 1) (n := 2) ?_ ?_ rest
      · intro j
        rw [Fin.eq_zero j]
        exact hCent
      · intro j
        have hj : Fin.natAdd 2 (Fin.natAdd 1 j) = Fin.natAdd 3 j := by
          apply Fin.ext
          simp
          omega
        rw [hj]
        simpa [gluedMap, appendMaps, pull] using congrFun h (Fin.natAdd 2 (Fin.natAdd n j))
  have ho₁ := congrArg Prod.fst hOut
  have hi₁ := congrArg Prod.fst hIn
  have ho₂ := congrArg Prod.snd hOut
  have hi₂ := congrArg Prod.snd hIn
  exact Prod.ext (splitLabelInjective (Prod.ext ho₁ hi₁))
    (splitLabelInjective (Prod.ext ho₂ hi₂))

theorem outsideSyndromeImage {r : Nat} (record : Syndrome r →+ BinaryWord (2*r+1)) :
    ∃ c, c ∉ Set.range record := by
  by_contra hn
  have surj : Function.Surjective record := by
    intro word
    by_contra missing
    exact hn ⟨word, missing⟩
  have sizes := Fintype.card_le_of_surjective _ surj
  simp only [Syndrome, BinaryWord, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, ← pow_add, show 2*r+1 = (r+r)+1 by omega] at sizes
  rw [pow_succ] at sizes
  have positive : 0 < (2 : Nat)^(r+r) := Nat.pow_pos (by decide)
  omega

def HasSharpSchedule (r : Nat) : Prop :=
  ∃ record : Syndrome r →+ BinaryWord (2*r+1), Function.Injective record ∧ JointSafe record

theorem sharpStep {r : Nat} (h : HasSharpSchedule r) : HasSharpSchedule (2+r) := by
  have count : 2 + ((2*r+1)+2) = 2*(2+r)+1 := by omega
  unfold HasSharpSchedule
  rw [← count]
  obtain ⟨record, inj, safe⟩ := h
  obtain ⟨extra, outside⟩ := outsideSyndromeImage record
  exact ⟨gluedMap record extra, gluedInjective record inj extra outside,
    gluedJointSafe record inj safe extra outside⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sharpTwo : HasSharpSchedule 2 := by
  refine ⟨outerMap, outerMapInjective, ?_⟩
  unfold JointSafe AtCut readout pauli bit outerMap byMasks outerMask
  decide +kernel

def rankThreeMask (i : Fin 7) : Nat :=
  if i = 0 then 41 else if i = 1 then 14 else if i = 2 then 52 else
    if i = 3 then 49 else if i = 4 then 46 else if i = 5 then 60 else 29

def rankThreeMap : Syndrome 3 →+ BinaryWord 7 := byMasks rankThreeMask

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem rankThreeInjective : Function.Injective rankThreeMap := by
  change ∀ a b, rankThreeMap a = rankThreeMap b → a = b
  unfold rankThreeMap byMasks rankThreeMask
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sharpThree : HasSharpSchedule 3 := by
  refine ⟨rankThreeMap, rankThreeInjective, ?_⟩
  unfold JointSafe AtCut readout pauli bit rankThreeMap byMasks rankThreeMask
  decide +kernel

/-- Uniform exact attainment in the abstract simultaneous-bit model. -/
theorem sharpUniform {r : Nat} (hr : 2 ≤ r) : HasSharpSchedule r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
      by_cases hTwo : r = 2
      · simpa [hTwo] using sharpTwo
      by_cases hThree : r = 3
      · simpa [hThree] using sharpThree
      have hrest : HasSharpSchedule (r-2) := ih (r-2) (by omega) (by omega)
      simpa [show 2+(r-2) = r by omega] using sharpStep hrest

#print axioms sharpUniform

end MathLab.HammingMeasurement.Uniform
