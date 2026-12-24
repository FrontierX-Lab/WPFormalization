import Papers.WP.Proof.Spectral.Funnel.ZetaAnalysis.SourceTargets
import Papers.WP.Proof.External.Classical.SchulzeFunnel.Continuity

/-! Exact fixed-surface BJP input approved by Root a6f5d40d... .
Primary math/0310364v2 Theorem1.1/Section3/equation4.1/Proposition4.5.
The product convention is the actual oriented hyperbolic primitive product,
represented by squared unoriented factors. No uniform pinching or eta input. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ModelZeta.Classical

private theorem positive_waist_restriction :
    WP.V5.Spectral.SchulzeExact.JointNormalizedContinuityTarget →
    ActualZetaContinuationExistsTarget := by
  rintro ⟨Z, hZ, _⟩
  refine ⟨fun s z => Z ⟨s.val, s.property.le⟩ z, ?_⟩
  intro s
  have hs := hZ ⟨s.val, s.property.le⟩
  exact ⟨hs.1.differentiableOn, hs.2⟩

/-- Positive-waist restriction with literal Euler agreement on Re z>1. -/
theorem actual_zeta_continuation_exists : ActualZetaContinuationExistsTarget := by
  exact positive_waist_restriction WP.V5.Spectral.SchulzePrior.joint_normalized_continuity

end WP.V5.Spectral.ModelZeta.Classical
