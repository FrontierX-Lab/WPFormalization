import Papers.WP.Proof.RandomGeometry.V5BCNative.OriginalSourceFCLT.Original
import Papers.WP.Proof.Probability.V5SpineClassicalProposal.BrownianPath

/-! The unshifted spine-label limit on the actual strict BC trajectory law. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WP.V5.Brownian.BC.OriginalSourceFCLT
open Common SourceConstruction StationaryRawAdapter
open WP.Probability WP.Probability.SpineClassicalProposal

/-- The original label is the finite log-sine sum on the actual strict
trajectory carrier, read as a measurable càdlàg path. -/
theorem strict_spine_original_label_process (θ : SpineType) (n : ℕ) :
    Measurable (fun ω : Spine θ.val => rawLabelPath n ω.val) ∧
      ∀ (ω : Spine θ.val) (t : Time), (rawLabelPath n ω.val).val t =
        trajectoryLabel ω.val ⌊((n + 1 : ℕ) : ℝ) * t.val⌋₊ /
          Real.sqrt ((n + 1 : ℕ) : ℝ) :=
  ⟨(measurable_rawLabelPath n).comp measurable_subtype_coe,
    fun ω t => rawLabelPath_val n ω.val t⟩

/-- The original integer-depth label process on the strict native spine converges in J1
with the same positive scale for every initial angle. -/
theorem strict_spine_raw_fclt_common_scale :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (θ : SpineType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (B : ℝ≥0 → ΩB → ℝ), IsBrownianReal B νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t = σ * B ⟨t.val, t.property.1⟩ ω) →
          LawConverges (fun _ : ℕ => strictLaw θ) (fun n ω => rawLabelPath n ω.val) νB Z := by
  obtain ⟨σ, hσ, hlimit⟩ := actual_source_raw_fclt_common_scale
  refine ⟨σ, hσ, ?_⟩
  intro θ ΩB _ νB _ B hB Z hZ hrepr
  let S : ClassicalSpineSource θ := ⟨strictLaw θ, inferInstance, strictLaw_cylinders θ⟩
  exact hlimit θ S ΩB νB B hB Z hZ hrepr

/-- The full original (Y.8) label process converges to the canonically
realized scaled Brownian path for each start, with a common positive scale. -/
theorem strict_spine_raw_fclt_for_brownian_motion :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (θ : SpineType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (B : ℝ≥0 → ΩB → ℝ), IsBrownianReal B νB →
        ∃ Z : ΩB → Path, AEMeasurable Z νB ∧
          (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t = σ * B ⟨t.val, t.property.1⟩ ω) ∧
          LawConverges (fun _ : ℕ => strictLaw θ) (fun n ω => rawLabelPath n ω.val) νB Z := by
  obtain ⟨σ, hσ, hLimit⟩ := strict_spine_raw_fclt_common_scale
  refine ⟨σ, hσ, ?_⟩
  intro θ ΩB _ νB _ B hB
  obtain ⟨Z, hZ, hPath⟩ := exists_ae_brownianPath νB B hB σ
  exact ⟨Z, hZ, hPath, hLimit θ ΩB νB B hB Z hZ hPath⟩

end WP.V5.Brownian.BC.OriginalSourceFCLT
