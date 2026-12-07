module

public import DecoderBridge

public section

namespace MathLab.Hamming

theorem exactOptimum (r : ℕ) (hr : 3 ≤ r) :
    HammingSource.HasCleanBitDecoder r (2*r+1) ∧
    ∀ n, HammingSource.HasDecoder r n → 2*r+1 ≤ n := by
  obtain ⟨record,inj,safe⟩ := MathLab.HammingMeasurement.Uniform.sharpUniform (by omega : 2 ≤ r)
  exact ⟨HammingSource.clean_decoder_of_safe record inj safe, fun _ => HammingSource.decoder_lower hr⟩

end MathLab.Hamming

#print axioms MathLab.Hamming.exactOptimum
