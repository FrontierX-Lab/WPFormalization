import Papers.WP.Proof.Local.DiscCoverExtraction
import Papers.WP.Proof.Local.DiscHorizontalEnergy
import Papers.WP.Proof.Local.DiscChartIntegral

/-! Disk capacity obstructs a sequence of arbitrarily cheap covers on the
same marked space, with a common positive root plateau. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Set Filter Metric
open scoped ContDiff ENNReal NNReal Manifold Topology
open WP.V5.Local WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry

namespace WP.V5.Spectral.PlanarCutoffs.DiscMetric

theorem no_disc_of_small_covers (X : ProperPointedMeasured) (C : ConformalRealization X)
    (δ : ℝ) (hδ : 0 < δ) (h : HasArbitrarilySmallCovers δ (toProperGHP X)) :
    letI := C.charts
    ¬ Nonempty (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ unitDisc) := by
  let _ := C.charts
  let _ := C.analytic
  rintro ⟨e⟩
  let b := out e X.root
  have hb : ContinuousAt (back e) b := (diff_back_at e (e X.root)).continuousAt
  have hm : ball X.root (min δ 1) ∈ 𝓝 (back e b) := by
    rw [show back e b = X.root from back_out e _]
    exact ball_mem_nhds _ (by positivity)
  have hz : b ∈ unitDisc := out_mem e _
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (unitDisc.isOpen.mem_nhds hz) (hb hm))
  obtain ⟨c,hc,hbound⟩ := disc_line_capacity b ρ hρ
  obtain ⟨f,hs,h1,g,hg,he,hk⟩ := disc_cover_extraction X δ hδ h (c / 4) (by positivity)
  have hl : LocallyLipschitz f := by
    intro x
    obtain ⟨K,_,hK⟩ := hk x
    exact ⟨K,hK⟩
  have hF := extend_locallyLipschitz e C.weight C.metric_eq hs hl
  have hone : ∀ z ∈ ball b ρ, extend e f z = 1 := by
    intro z hzb
    rw [extend,ite_eq_left (show z ∈ unitDisc from (hball hzb).1)]
    exact h1 _ (hball hzb).2
  have hzero : ∀ z : ℂ, 1 ≤ ‖z‖ → extend e f z = 0 := by
    intro z hzn
    apply (extend_zero_outside e hs _).self_of_nhds
    change z ∉ ball (0 : ℂ) 1
    simpa using hzn
  have hmin := hbound _ hF hone hzero _ (measurable_horizontalSq hF.continuous)
    (horizontal_deriv_sq_le _)
  have hmax := disc_integral_bound e C.weight C.metric_eq hk hs hg
  rw [← C.area_eq] at hmax
  have hle := (hmin.trans hmax).trans (mul_le_mul_right he.le 2)
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  linarith

end WP.V5.Spectral.PlanarCutoffs.DiscMetric
