import Papers.WP.Proof.RandomGeometry.V5BCNative.OriginalSourceFCLT.Canonical
import Papers.WP.Proof.Probability.StandardWiener

/-! The literal (Y.8) limit law on the constructed standard Wiener space. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped NNReal

namespace WP.V5.Brownian.BC.OriginalSourceFCLT

open Common SourceConstruction StationaryRawAdapter
open WP.Probability WP.Probability.SpineClassicalProposal WP.Probability.Wiener

/-- Read the unit-time path with the common scale in (Y.8). -/
def scaledUnitWienerPath (σ : ℝ) (ω : C(ℝ≥0, ℝ)) : Path :=
  ⟨fun t => σ * ω ⟨t.val, t.property.1⟩,
    (continuous_const.mul (ω.continuous.comp (continuous_subtype_val.subtype_mk _))).isCadlag⟩

theorem measurable_scaledUnitWienerPath (σ : ℝ) : Measurable (scaledUnitWienerPath σ) := by
  change @Measurable _ _ _ (MeasurableSpace.comap Path.val inferInstance) _
  exact measurable_comap_iff.mpr (measurable_pi_iff.mpr fun t =>
    (ContinuousMap.measurable_eval (⟨t.val, t.property.1⟩ : ℝ≥0)).const_mul σ)

/-- Each original strict start converges to the same scaled Wiener law, with the
standard Wiener probability constructed on continuous paths. -/
theorem strict_spine_raw_fclt_with_Wiener_law :
    ∃ σ : ℝ, 0 < σ ∧ ∀ θ : SpineType,
      LawConverges (fun _ : ℕ => strictLaw θ) (fun n ω => rawLabelPath n ω.val)
        standardWienerPathLaw.toMeasure (scaledUnitWienerPath σ) := by
  obtain ⟨σ, hσ, hlimit⟩ := strict_spine_raw_fclt_common_scale
  refine ⟨σ, hσ, fun θ => ?_⟩
  exact hlimit θ (C(ℝ≥0, ℝ)) standardWienerPathLaw.toMeasure (fun t ω => ω t)
    coordinate_isBrownian_standardWienerPathLaw _ (measurable_scaledUnitWienerPath σ).aemeasurable
    (ae_of_all _ fun _ _ => rfl)

end WP.V5.Brownian.BC.OriginalSourceFCLT
