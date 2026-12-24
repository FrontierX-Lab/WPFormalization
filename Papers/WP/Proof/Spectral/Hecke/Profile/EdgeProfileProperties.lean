import Papers.WP.Proof.Spectral.Hecke.Profile.EdgeProfileBasics

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.HeckeProfileProof
open Set Filter MeasureTheory WP.V5.Task2.CriticalMoving
open scoped Topology ENNReal

/-- Complete existing profile head: actual Poincare exponent composition,
closed endpoint, strict monotonicity, limit and finite superlevel volume. -/
theorem edge_profile_properties_proved :
    ContinuousOn edgeProfile (Ici 0) ∧ StrictAntiOn edgeProfile (Ici 0) ∧
    edgeProfile 0 = 1 / 4 ∧ Tendsto edgeProfile atTop (𝓝 0) ∧
    (∀ y : ℝ, 0 ≤ y → 0 < edgeProfile y ∧ edgeProfile y ≤ 1 / 4) ∧
    (∀ t : ℝ, 0 < t → t < 1 / 4 → edgeProfileTailMeasure t < ⊤) := by
  exact ⟨edgeProfile_continuousOn,edgeProfile_strictAntiOn,edgeProfile_at_zero,
    edgeProfile_tendsto_zero,edgeProfile_bounds,fun t ht _=>edgeProfileTailMeasure_finite t ht⟩

end WP.V5.Spectral.HeckeProfileProof
