import Papers.WP.Proof.Geometry.MeasuredScaling.CompactBounds
import Papers.WP.Proof.RandomGeometry.V5BCNative.AnalyticClosure.IntermediateNormalization
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereOriginalReadout

/-! Exact simultaneous distance and mass normalization of the actual
duration-one Brownian sphere at the intermediate WP size. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory WP.V5.MeasuredGeometry
open scoped NNReal Topology unitInterval

namespace WP.V5.Brownian

open WP.V5.Brownian.AnalyticClosure
open WP.V5.Brownian.MeasuredReroot WP.V5.Brownian.TangentCoding

/-- The original intermediate distance multiplier is strictly positive
at positive observation radii and scales, including the ceiling. -/
theorem intermediateBrownianDistance_pos (R α L : ℝ) (hR : 0 < R)
    (hα : 0 < α) (hL : 0 < L) :
    0 < cWP * ((intermediateSize R α L : ℝ) ^ (1 / 4 : ℝ) / L) := by
  have hSize : 0 < intermediateSize R α L := Nat.ceil_pos.mpr (by positivity)
  exact mul_pos actual_cWP_pos (div_pos (Real.rpow_pos_of_pos (by exact_mod_cast hSize) _) hL)

/-- The canonical rooted duration-one Brownian sphere has the exact
intermediate limit factors `Λ = cWP R / α` and `Λ⁴` in compact GHP.
The root and both measures are on the same actual contour code. -/
theorem actual_intermediate_brownian_scaling
    (R α : ℝ) (hR : 0 < R) (hα : 0 < α)
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hScale : Tendsto L atTop atTop)
    (w : LifetimeLabelPaths) (t : unitInterval) :
    let X := originalMeasuredSphereLimitAt 1 zero_lt_one w t
    let A n := cWP * ((intermediateSize R α (L n) : ℝ) ^ (1 / 4 : ℝ) / L n)
    let B n := (2 * Real.pi * ((intermediateSize R α (L n) : ℝ) - 1) /
      (vWP * (L n) ^ 4)).toNNReal
    let Λ := cWP * R / α
    let hΛ : 0 < Λ := div_pos (mul_pos actual_cWP_pos hR) hα
    let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
    Tendsto (fun n => toCompactGHP
      (scaleCompact X (A n) (intermediateBrownianDistance_pos R α (L n) hR hα (hL n)) (B n)))
      atTop (𝓝 (toCompactGHP (scaleCompact X Λ hΛ (Λ ^ 4).toNNReal))) := by
  dsimp only
  have hNorm := actual_intermediate_distance_and_area_normalization R α hR hα
  apply compact_ghp_rescaling_tendsto
  · simpa only [mul_div_assoc, Function.comp_apply] using (hNorm.1.comp hScale).const_mul cWP
  · exact continuous_real_toNNReal.continuousAt.tendsto.comp (hNorm.2.comp hScale)

/-- The normalized comparison spheres converge in law on the same path–root
probability space. The hypothesis records measurability of the original
compact GHP readouts, including both original scaled masses and roots. -/
theorem actual_intermediate_brownian_scaling_law
    (R α : ℝ) (hR : 0 < R) (hα : 0 < α)
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hScale : Tendsto L atTop atTop)
    (S : ProbabilityMeasure (LifetimeLabelPaths × unitInterval)) :
    let C (p : LifetimeLabelPaths × unitInterval) :=
      originalMeasuredSphereLimitAt 1 zero_lt_one p.1 p.2
    let A n := cWP * ((intermediateSize R α (L n) : ℝ) ^ (1 / 4 : ℝ) / L n)
    let B n := (2 * Real.pi * ((intermediateSize R α (L n) : ℝ) - 1) /
      (vWP * (L n) ^ 4)).toNNReal
    let Λ := cWP * R / α
    let hΛ : 0 < Λ := div_pos (mul_pos actual_cWP_pos hR) hα
    let F n p := toCompactGHP
      (scaleCompact (C p) (A n) (intermediateBrownianDistance_pos R α (L n) hR hα (hL n)) (B n))
    let G p := toCompactGHP (scaleCompact (C p) Λ hΛ (Λ ^ 4).toNNReal)
    let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
    (∀ n, Measurable (F n)) → Measurable G →
      Tendsto (fun n => S.map (F n)) atTop (𝓝 (S.map G)) := by
  intro C A B Λ hΛ F G m hF hG
  let _ : MetricSpace CompactGHP := m
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hReadout (D : LifetimeLabelPaths × unitInterval → CompactGHP) (hD : Measurable D) :
      (∫ x, f x ∂(S.map D).toMeasure) = ∫ p, f (D p) ∂S.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map hD.aemeasurable f.continuous.aestronglyMeasurable]
  simp_rw [hReadout _ (hF _), hReadout _ hG]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ : LifetimeLabelPaths × unitInterval => ‖f‖)
    (Eventually.of_forall fun n => (f.continuous.measurable.comp (hF n)).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun p => f.norm_coe_le_norm (F n p))
    (integrable_const _) (Eventually.of_forall fun p => ?_)
  have h : Tendsto (fun n => F n p) atTop (𝓝 (G p)) :=
    actual_intermediate_brownian_scaling R α hR hα L hL hScale p.1 p.2
  exact f.continuous.continuousAt.tendsto.comp h

end WP.V5.Brownian
