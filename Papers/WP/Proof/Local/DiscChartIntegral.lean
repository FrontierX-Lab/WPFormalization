import Papers.WP.Proof.Local.DiscMetricCharts
import Papers.WP.Proof.Geometry.ConformalRiemannianNormal.Area
import Mathlib.MeasureTheory.Function.Jacobian

/-! Integrating the horizontal slope after conformal transport, using
the first-chart decomposition of the original area measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Metric
open scoped ContDiff ENNReal NNReal Manifold Topology
open WP.V5.Local WP.V5.Geometry.ConformalNormal

namespace WP.V5.Spectral.PlanarCutoffs.DiscMetric

variable {M : Type*} [MetricSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M]
  (e : M ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ unitDisc) {A : CountableAtlas M} (w : AtlasWeight M A)
  (hmet : ∀ p q, ENNReal.ofReal (dist p q) = intrinsicEDist w p q)
  {f : M → ℝ} {g : M → ℝ≥0∞}
  (hlocal : ∀ x, ∃ K : ℝ≥0, ENNReal.ofReal ((K : ℝ) ^ 2) ≤ g x ∧
    ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)

include hmet hlocal in
theorem chart_integrand_bound (i : ℕ) {z : ℂ} (hz : z ∈ (A.chart i).target) :
    ENNReal.ofReal (‖deriv (out e ∘ (A.chart i).symm) z‖ ^ 2) *
      horizontalSq (extend e f) (out e ((A.chart i).symm z)) ≤
    2 * (ENNReal.ofReal (w.weight i z) * g ((A.chart i).symm z)) := by
  let H := (A.chart i) ∘ back e
  let J := out e ∘ (A.chart i).symm
  have hx : back e (J z) ∈ (A.chart i).source := by
    simp only [J,Function.comp_apply,back_out]
    exact (A.chart i).map_target hz
  obtain ⟨K,hK,U,hu,hl⟩ := hlocal ((A.chart i).symm z)
  have hb : back e (J z) = (A.chart i).symm z := back_out e _
  obtain ⟨V,hV,hv⟩ := local_control e w hmet i (z := J z) (out_mem e _) hx f
    (show U ∈ 𝓝 (back e (J z)) by rw [hb]; exact hu) hl
  have hH : DifferentiableAt ℂ H (J z) :=
    (backward_chart e A i (out_mem e _) hx).differentiableAt (by simp)
  have hr : A.chart i (back e (J z)) = z := by rw [hb,(A.chart i).right_inv hz]
  have hh := horizontalSq_le_of_local (extend e f) hH
      (K * Real.sqrt (2 * w.weight i z)) (by
        filter_upwards [hV] with y hy
        have h := hv y hy (J z) (mem_of_mem_nhds hV)
        simp only [H, Function.comp_apply, hr] at h ⊢
        exact h)
  have hd : ‖deriv H (J z)‖ * ‖deriv J z‖ = 1 := pair_deriv e A i hz
  have hp := w.positive i z hz
  refine (mul_le_mul_right hh (ENNReal.ofReal (‖deriv J z‖ ^ 2))).trans ?_
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right hK _) 2)
  rw [← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul hp.le,
    ← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  calc
    _ = (K : ℝ) ^ 2 * Real.sqrt (2 * w.weight i z) ^ 2 *
        (‖deriv H (J z)‖ * ‖deriv J z‖) ^ 2 := by ring
    _ = _ := by rw [hd,Real.sq_sqrt (by positivity)]; ring

variable [MeasurableSpace M] [BorelSpace M]

include hmet hlocal in
theorem chart_integral_bound (hg : Measurable g) (i : ℕ) :
    (∫⁻ z in (out e ∘ (A.chart i).symm) '' coordinateCell A i,
      horizontalSq (extend e f) z) ≤
      2 * ∫⁻ z in coordinateCell A i, g ((A.chart i).symm z) ∂coordinateArea w i := by
  let J := out e ∘ (A.chart i).symm
  let L := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv J z)).restrictScalars ℝ
  have hd : ∀ z ∈ coordinateCell A i, HasFDerivWithinAt J (L z) (coordinateCell A i) z := by
    intro z hz
    have h : DifferentiableAt ℂ J z := (forward_chart e A i hz.1).differentiableAt (by simp)
    exact (h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hi : InjOn J (coordinateCell A i) := by
    refine LeftInvOn.injOn (f₁' := A.chart i ∘ back e) ?_
    intro z hz
    simp only [J, Function.comp_apply, back_out, (A.chart i).right_inv hz.1]
  have hm := coordinateCell_measurable A i
  have h₁ := ((w.continuous i).mono (coordinateCell_subset A i)).aemeasurable
    (μ := volume) hm
  have h₂ := ((A.chart i).continuousOn_symm.mono (coordinateCell_subset A i)).aemeasurable
    (μ := volume) hm
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm hd hi,
    coordinateArea, restrict_withDensity hm,
    lintegral_withDensity_eq_lintegral_mul₀ (g := fun x => g ((A.chart i).symm x))
      h₁.ennreal_ofReal (hg.comp_aemeasurable h₂),
    ← lintegral_const_mul' _ _ (by norm_num)]
  apply setLIntegral_mono' hm
  intro z hz
  simp only [L,complex_derivative_area]
  exact chart_integrand_bound e w hmet hlocal i hz.1

include hmet hlocal in
theorem disc_integral_bound (hc : HasCompactSupport f) (hg : Measurable g) :
    (∫⁻ z : ℂ, horizontalSq (extend e f) z) ≤ 2 * ∫⁻ x, g x ∂areaMeasure w := by
  let G := horizontalSq (extend e f)
  let S := fun i => (out e ∘ (A.chart i).symm) '' coordinateCell A i
  have hcov : (unitDisc : Set ℂ) ⊆ ⋃ i, S i := by
    intro z hz
    let p := back e z
    let i := chartIndex A p
    have hp := chartIndex_mem A p
    refine mem_iUnion.mpr ⟨i, A.chart i p,
      (coordinateCell_at A i p hp).mpr (point_mem_first_cell A p),?_⟩
    rw [Function.comp_apply, (A.chart i).left_inv hp]
    exact out_back e hz
  have hz : (unitDisc : Set ℂ).indicator G = G := by
    apply indicator_eq_self.mpr
    intro z h
    by_contra hd
    exact h (horizontalSq_zero (extend_zero_outside e hc hd))
  have he := lintegral_indicator (μ := volume) unitDisc.isOpen.measurableSet G
  rw [hz] at he
  rw [he, areaMeasure, lintegral_sum_measure, ← ENNReal.tsum_mul_left]
  refine (lintegral_mono_set hcov).trans ((lintegral_iUnion_le S G).trans ?_)
  apply ENNReal.tsum_le_tsum
  intro i
  rw [lintegral_map' hg.aemeasurable (inverse_aemeasurable w i)]
  exact chart_integral_bound e w hmet hlocal hg i

end WP.V5.Spectral.PlanarCutoffs.DiscMetric
