module

public import HammingUniformOptimality
public import SourceSpec

@[expose] public section

namespace HammingSource

open MathLab.HammingMeasurement.Uniform

theorem atCut_faultWord {r n : ℕ} (record : Record r n) (a b : Bits r) (p q : Fin 3)
    (k : Fin n) (v : ZMod 2)
    (h : record (single a p) = faultWord record k v b q) :
    AtCut k (readout record a p) (readout record b q) := by
  constructor
  · intro i hi
    change bit (record (single a p) i) = false
    rw [h]
    simp [faultWord, hi, bitZero]
  · intro i hi
    change bit (record (single a p) i) = bit (record (single b q) i)
    rw [h]
    simp [faultWord, not_lt_of_ge hi.le, ne_of_gt hi]

theorem clean_decoder_of_safe {r n : ℕ} (record : Record r n)
    (inj : Function.Injective record) (safe : JointSafe record) : HasCleanBitDecoder r n := by
  classical
  let admissible (w : Bits n) (e : Bits r × Fin 3) :=
    e.1 ≠ 0 ∧ record (single e.1 e.2) = w
  let decoder (w : Bits n) : Correction r :=
    if h : ∃ e, admissible w e then some (Classical.choose h) else none
  have sound (w : Bits n) (e : Bits r × Fin 3) (h : decoder w = some e) : admissible w e := by
    unfold decoder at h
    split at h
    · rename_i hex
      have he : Classical.choose hex = e := Option.some.inj h
      exact he ▸ Classical.choose_spec hex
    · contradiction
  have no_error (w : Bits n) (h : ¬ ∃ e, admissible w e) : decoder w = none := dite_eq_right h
  have clean (a : Bits r) (p : Fin 3) (ha : a ≠ 0) :
      decoder (record (single a p)) = some (a,p) := by
    unfold decoder
    have hex : ∃ e, admissible (record (single a p)) e := ⟨(a,p), ha,rfl⟩
    rw [dite_eq_left hex]
    obtain ⟨hc,he⟩ := Classical.choose_spec hex
    have hb : readout record (Classical.choose hex).1 (Classical.choose hex).2 = readout record a p :=
      funext fun i => congrArg bit (congrFun he i)
    obtain ⟨he1,he2⟩ := cleanPauliUnique record inj _ _ hc _ _ hb
    exact congrArg some (Prod.ext he1 he2)
  have internal (k : Fin n) (v : ZMod 2) (b : Bits r) (q : Fin 3) (e : Bits r × Fin 3)
      (h : decoder (faultWord record k v b q) = some e) : e.1 = b := by
    obtain ⟨h0,hw⟩ := sound _ e h
    exact (safe e.1 b e.2 q k (atCut_faultWord record e.1 b e.2 q k v hw)).resolve_left h0
  refine ⟨record,decoder,⟨?_, ?_, clean, ?_⟩,?_⟩
  · intro w a p h
    exact (sound w (a,p) h).1
  · apply no_error
    rintro ⟨⟨a,p⟩,ha,h⟩
    have hb : readout record a p = readout record 0 p := by
      funext i
      change bit (record (single a p) i) = bit (record (single 0 p) i)
      have hz : single (0 : Bits r) p = 0 := by simp [single]
      simp [hz,h]
    exact ha (cleanPauliUnique record inj a 0 ha p p hb).1
  · intro k v b q _
    cases h : decoder (faultWord record k v b q) with
    | none => exact Or.inl rfl
    | some e =>
      obtain ⟨a,p⟩ := e
      exact Or.inr ⟨p, congrArg some (Prod.ext (internal k v b q (a,p) h) rfl)⟩
  · intro k v q
    cases h : decoder (faultWord record k v 0 q) with
    | none => rfl
    | some e => exact ((sound _ e h).1 (internal k v 0 q e h)).elim

theorem decoder_lower {r n : ℕ} (hr : 3 ≤ r) (h : HasDecoder r n) : 2*r+1 ≤ n := by
  obtain ⟨record, decoder, spec⟩ := h
  cases n with
  | zero =>
    have hr0 : 0 < r := by omega
    let a : Bits r := fun _ => 1
    have ha : a ≠ 0 := by
      intro h
      have he : (1 : ZMod 2) = 0 := congrFun h ⟨0,hr0⟩
      exact (by decide : (1 : ZMod 2) ≠ 0) he
    have hz : record (single a 0) = 0 := funext fun i => Fin.elim0 i
    have hc := spec.input a 0 ha
    rw [hz,spec.clean] at hc
    contradiction
  | succ m =>
    apply MathLab.HammingMeasurement.lower_bound (by omega : 2 ≤ r) (splitReadout record)
    intro a b ha hb hab p q
    constructor
    · intro h
      have hfull : record (single a p) = record (single b q) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact congrArg Prod.fst h
        · exact congrFun (congrArg Prod.snd h) j
      exact hab (congrArg Prod.fst (Option.some.inj ((spec.input a p ha).symm.trans
        ((congrArg decoder hfull).trans (spec.input b q hb)))))
    · intro h
      have hfull : faultWord record 0 0 a p = record (single b q) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · have hz := congrArg Prod.fst h
          change (0 : ZMod 2) = record (single b q) 0 at hz
          simpa [faultWord] using hz
        · have hs := congrFun (congrArg Prod.snd h) j
          change record (single a p) j.succ = record (single b q) j.succ at hs
          simpa [faultWord] using hs
      have hc := spec.input b q hb
      rw [← hfull] at hc
      rcases spec.internal 0 0 a p ha with hh | ⟨t,hh⟩
      · rw [hh] at hc
        contradiction
      · exact hab (congrArg Prod.fst (Option.some.inj (hh.symm.trans hc)))

end HammingSource
