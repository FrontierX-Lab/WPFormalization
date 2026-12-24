import Papers.WP.Proof.Geometry.MeasuredScaling.CompactTransfer
import Papers.WP.Proof.RandomGeometry.V5BCNative.IntermediateBrownianScaling
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalSphereBorel

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory WP.V5.MeasuredGeometry
open scoped NNReal Topology unitInterval

namespace WP.V5.Brownian

open WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding

/-- The original intermediate Brownian readouts are measurable and their
laws converge by continuous rescaling of the actual original code. -/
theorem actual_intermediate_brownian_scaling_law_of_original_readout
    (R α : ℝ) (hR : 0 < R) (hα : 0 < α)
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hScale : Tendsto L atTop atTop)
    (S : ProbabilityMeasure (LifetimeLabelPaths × unitInterval)) :
    let C (p : LifetimeLabelPaths × unitInterval) :=
      toCompactGHP (originalMeasuredSphereLimitAt 1 zero_lt_one p.1 p.2)
    let A n := cWP * ((intermediateSize R α (L n) : ℝ) ^ (1 / 4 : ℝ) / L n)
    let B n := (2 * Real.pi * ((intermediateSize R α (L n) : ℝ) - 1) /
      (vWP * (L n) ^ 4)).toNNReal
    let Λ := cWP * R / α
    let hΛ : 0 < Λ := div_pos (mul_pos actual_cWP_pos hR) hα
    let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
    Tendsto (fun n => S.map (compactGHPRescale (A n)
        (intermediateBrownianDistance_pos R α (L n) hR hα (hL n)) (B n) ∘ C))
        atTop (𝓝 (S.map (compactGHPRescale Λ hΛ (Λ ^ 4).toNNReal ∘ C))) := by
  intro C A B Λ hΛ instMetric
  let _ : MetricSpace CompactGHP := instMetric
  have hC : Measurable C := measurable_originalMeasuredSphereLimitAt 1 zero_lt_one
  exact actual_intermediate_brownian_scaling_law R α hR hα L hL hScale S
    (fun n => (compact_ghp_rescale_lipschitz (A n)
      (intermediateBrownianDistance_pos R α (L n) hR hα (hL n)) (B n)).continuous.measurable.comp hC)
    ((compact_ghp_rescale_lipschitz Λ hΛ (Λ ^ 4).toNNReal).continuous.measurable.comp hC)

end WP.V5.Brownian
