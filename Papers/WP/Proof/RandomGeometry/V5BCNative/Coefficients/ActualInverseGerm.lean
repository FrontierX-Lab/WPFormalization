import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.ReciprocalAnalytic

/-! The actual complex local inverse of S, constructed with Mathlib's analytic
inverse theorem. This is a genuine germ, not a paper-result specification. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open WP WP.Analysis Set Filter
open scoped Topology

lemma scaledInverseMap_zero : scaledInverseMap 0=0 := by
  simp [scaledInverseMap,WP.X]

lemma scaledInverseMap_deriv_zero : deriv scaledInverseMap 0=1 := by
  rw [(scaledInverseMap_hasDerivAt 0).deriv,mul_zero]
  exact derivX_zero

lemma scaledInverseMap_deriv_zero_ne : deriv scaledInverseMap 0≠0 := by
  rw [scaledInverseMap_deriv_zero]
  exact one_ne_zero

def actualInverseGerm : ℂ→ℂ :=
  (scaledInverseMap_entire.analyticAt 0).hasStrictDerivAt.localInverse
    scaledInverseMap (deriv scaledInverseMap 0) 0 scaledInverseMap_deriv_zero_ne

lemma actualInverseGerm_analytic : AnalyticAt ℂ actualInverseGerm 0 := by
  have h := (scaledInverseMap_entire.analyticAt 0).analyticAt_localInverse
    scaledInverseMap_deriv_zero_ne
  simpa only [actualInverseGerm,scaledInverseMap_zero] using h

lemma actualInverseGerm_zero : actualInverseGerm 0=0 := by
  have h := ((scaledInverseMap_entire.analyticAt 0).hasStrictDerivAt.eventually_left_inverse
    scaledInverseMap_deriv_zero_ne).self_of_nhds
  simpa only [actualInverseGerm,scaledInverseMap_zero] using h

lemma actualInverseGerm_right_inverse :
    ∀ᶠ z:ℂ in 𝓝 0, scaledInverseMap (actualInverseGerm z)=z := by
  have h := (scaledInverseMap_entire.analyticAt 0).hasStrictDerivAt.eventually_right_inverse
    scaledInverseMap_deriv_zero_ne
  simpa only [actualInverseGerm,scaledInverseMap_zero] using h

lemma actualInverseGerm_left_inverse :
    ∀ᶠ z:ℂ in 𝓝 0, actualInverseGerm (scaledInverseMap z)=z :=
  (scaledInverseMap_entire.analyticAt 0).hasStrictDerivAt.eventually_left_inverse
    scaledInverseMap_deriv_zero_ne

lemma actualInverseGerm_implicit :
    ∀ᶠ z:ℂ in 𝓝 0, actualInverseGerm z=z*besselReciprocal (actualInverseGerm z) := by
  have hmem : ∀ᶠ z:ℂ in 𝓝 0,
      actualInverseGerm z∈Metric.ball 0 reciprocalRadius := by
    have ht : Tendsto actualInverseGerm (𝓝 0) (𝓝 (0:ℂ)) := by
      simpa only [actualInverseGerm_zero] using actualInverseGerm_analytic.continuousAt.tendsto
    exact ht.eventually (Metric.isOpen_ball.mem_nhds
      (by simpa only [Metric.mem_ball,dist_self] using reciprocalRadius_pos))
  filter_upwards [hmem,actualInverseGerm_right_inverse] with z hz hi
  have h := scaledInverseMap_mul_reciprocal _ hz
  rw [hi] at h
  exact h.symm

lemma analyticMarkedGerm_analytic (θ:ℝ) :
    AnalyticAt ℂ (fun z=>markedEntire θ (actualInverseGerm z)) 0 :=
  ((markedEntire_entire θ).analyticAt _).comp actualInverseGerm_analytic

end WP.V5.Brownian.BC.CoefficientRoot
