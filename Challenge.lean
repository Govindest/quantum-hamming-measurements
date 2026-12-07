module

public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace HammingSource

abbrev Bits (n : ℕ) := Fin n → ZMod 2
abbrev Syndrome (r : ℕ) := Bits r × Bits r
abbrev Record (r n : ℕ) := Syndrome r →+ Bits n
abbrev Correction (r : ℕ) := Option (Bits r × Fin 3)

/-- The input syndrome at a site, for types X, Z, Y in that order. -/
def single {r : ℕ} (a : Bits r) (p : Fin 3) : Syndrome r :=
  if p = 0 then (a, 0) else if p = 1 then (0, a) else (a, a)

/-- One clean-input fault. Earlier bits are ideal, the current bit is free, and
later bits detect the residual Pauli. A zero site denotes a bit-only fault. -/
def faultWord {r n : ℕ} (record : Record r n) (k : Fin n) (v : ZMod 2)
    (b : Bits r) (q : Fin 3) : Bits n :=
  fun i => if i < k then 0 else if i = k then v else record (single b q) i

/-- A decoder specification in the single-location, site-support model.
A bit-only fault may leave a correction on one site. For a nonzero data
fault, charge the support of the residual Pauli after correction. -/
structure Decodes {r n : ℕ} (record : Record r n) (decode : Bits n → Correction r) : Prop where
  normalized : ∀ w a p, decode w = some (a, p) → a ≠ 0
  clean : decode 0 = none
  input : ∀ a p, a ≠ 0 → decode (record (single a p)) = some (a, p)
  internal : ∀ k v b q, b ≠ 0 →
    decode (faultWord record k v b q) = none ∨
    ∃ p, decode (faultWord record k v b q) = some (b, p)

def HasDecoder (r n : ℕ) : Prop :=
  ∃ record : Record r n, ∃ decode : Bits n → Correction r, Decodes record decode

def HasCleanBitDecoder (r n : ℕ) : Prop :=
  ∃ record : Record r n, ∃ decode : Bits n → Correction r,
    Decodes record decode ∧ ∀ k v q, decode (faultWord record k v 0 q) = none

end HammingSource

namespace MathLab.Hamming

/-- Exactly 2r+1 data-stabilizer measurements are necessary and sufficient in
the specified fixed-sequence abstract model. The attaining decoder leaves data
unchanged on an isolated measurement-bit fault. -/
theorem exactOptimum (r : ℕ) (hr : 3 ≤ r) :
    HammingSource.HasCleanBitDecoder r (2*r+1) ∧
    ∀ n, HammingSource.HasDecoder r n → 2*r+1 ≤ n := by
  sorry

end MathLab.Hamming
