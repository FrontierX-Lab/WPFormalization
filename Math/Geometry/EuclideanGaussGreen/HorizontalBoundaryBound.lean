import Math.Geometry.EuclideanGaussGreen.DirectionalDerivative
import Math.Geometry.EuclideanGaussGreen.TranslationIntegral
import Math.Geometry.EuclideanGaussGreen.Integrability
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal MeasureTheory

namespace WP.Geometry.Classical

/-- Derive the Lipschitz constant from the actual continuous compactly
supported derivative. -/
private theorem exists_lipschitzWith_compactTest (φ : ℂ → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∃ L : ℝ≥0, LipschitzWith L φ := by
  let d := fderiv ℝ φ
  have hd : Continuous d := hφ.continuous_fderiv (by norm_num)
  have hC : IsCompact (tsupport d) := hc.fderiv ℝ
  obtain ⟨B, hB⟩ := hC.bddAbove_image hd.norm.continuousOn
  let L := Real.toNNReal B
  refine ⟨L, lipschitzWith_of_nnnorm_fderiv_le (hφ.differentiable (by norm_num)) ?_⟩
  intro z
  apply NNReal.coe_le_coe.mp
  change ‖fderiv ℝ φ z‖ ≤ max B 0
  by_cases hz : z ∈ tsupport d
  · exact (hB ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  · have hdz : d z = 0 := image_eq_zero_of_notMem_tsupport hz
    change ‖d z‖ ≤ max B 0
    rw [hdz, norm_zero]
    exact le_max_right _ _

/-- The horizontal integration-by-parts boundary estimate for the exact
Euclidean plane and any measurable set with locally finite frontier length.
The coefficient on the right is one. -/
theorem abs_integral_horizontal_derivative_le_frontier
    (E : Set ℂ) (hE : MeasurableSet E)
    (hfront : ∀ K : Set ℂ, IsCompact K →
      (μH[1] : Measure ℂ) (frontier E ∩ K) ≠ ∞)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    |∫ z in E, fderiv ℝ φ z 1| ≤ ∫ z in frontier E, |φ z| ∂(μH[1] : Measure ℂ) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_compactTest φ hφ hc
  let K := Metric.cthickening 1 (tsupport φ)
  let ν := (μH[1] : Measure ℂ).restrict (frontier E ∩ K)
  have hKcompact : IsCompact K := hc.cthickening
  letI : IsFiniteMeasure ν := ⟨by
    change (μH[1] : Measure ℂ).restrict (frontier E ∩ K) univ < ∞
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr (hfront K hKcompact)⟩
  have hφint : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hc
  have hφfront : IntegrableOn (fun z => |φ z|) (frontier E) (μH[1] : Measure ℂ) := by
    simpa only [Real.norm_eq_abs] using
      integrableOn_frontier_compactTest_norm E hfront φ hφ.continuous hc
  have hφν : Integrable (fun z => |φ z|) ν := hφfront.mono_set inter_subset_left
  let B : ℝ := ∫ z in frontier E, |φ z| ∂(μH[1] : Measure ℂ)
  have hνB : (∫ z, |φ z| ∂ν) ≤ B :=
    setIntegral_mono_set hφfront (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (Filter.Eventually.of_forall fun _ hz => hz.1)
  have hStep (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) 1) :
      |∫ z in E, (φ (z + (h : ℂ)) - φ z) / h| ≤ B + ν.real univ * ((L : ℝ) * h) := by
    have hK z (hz : φ z ≠ 0) t (ht : t ∈ Icc (0 : ℝ) h) : z - (t : ℂ) ∈ K :=
      Metric.mem_cthickening_of_dist_le (z - (t : ℂ)) z 1 _ (subset_tsupport _ hz) (by
        rw [dist_eq_norm, sub_right_comm z (t : ℂ) z, sub_self, zero_sub, norm_neg,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact ht.2.trans hh.2)
    have hSize := lintegral_horizontalChange_le E hE hh.1 hL K hK
    change (∫⁻ z in horizontalChange E h, ENNReal.ofReal |φ z|) ≤
      ENNReal.ofReal h * ∫⁻ z, ENNReal.ofReal (|φ z| + (L : ℝ) * h) ∂ν at hSize
    have hRight : Integrable (fun z => |φ z| + (L : ℝ) * h) ν :=
      hφν.add (integrable_const _)
    rw [← ofReal_integral_eq_lintegral_ofReal hφint.abs.integrableOn
      (Filter.Eventually.of_forall fun _ => abs_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hRight (Filter.Eventually.of_forall fun _ => by
        exact add_nonneg (abs_nonneg _) (mul_nonneg L.coe_nonneg hh.1.le)),
      ← ENNReal.ofReal_mul hh.1.le] at hSize
    have hp : 0 ≤ h * ∫ z, (|φ z| + (L : ℝ) * h) ∂ν :=
      mul_nonneg hh.1.le (integral_nonneg fun _ =>
        add_nonneg (abs_nonneg _) (mul_nonneg L.coe_nonneg hh.1.le))
    have hBound := (ENNReal.ofReal_le_ofReal_iff hp).mp hSize
    rw [integral_div, abs_div, abs_of_pos hh.1]
    apply (div_le_iff₀ hh.1).mpr
    calc
      _ ≤ ∫ z in horizontalChange E h, |φ z| := abs_setIntegral_horizontal_difference_le E hE hφint h
      _ ≤ h * ∫ z, (|φ z| + (L : ℝ) * h) ∂ν := hBound
      _ ≤ (B + ν.real univ * ((L : ℝ) * h)) * h := by
        rw [integral_add hφν (integrable_const _), integral_const, smul_eq_mul, mul_comm h]
        exact mul_le_mul_of_nonneg_right (add_le_add_left hνB _) hh.1.le
  have hSmall : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h ∈ Ioc 0 1 := by
    have hNear : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), h ≤ 1 := Iic_mem_nhds zero_lt_one
    have hLe : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h ≤ 1 :=
      hNear.filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hLe] with h h₀ h₁
    exact ⟨h₀, h₁⟩
  have hLeft := continuous_abs.continuousAt.tendsto.comp
    (tendsto_integral_horizontal_difference E φ hφ hc hL)
  have hR : Continuous (fun h : ℝ => B + ν.real univ * ((L : ℝ) * h)) :=
    continuous_const.add (continuous_const.mul (continuous_const.mul continuous_id))
  have hRight : Tendsto (fun h : ℝ => B + ν.real univ * ((L : ℝ) * h))
      (𝓝[>] (0 : ℝ)) (𝓝 B) := by
    have hLimit : Tendsto (fun h : ℝ => B + ν.real univ * ((L : ℝ) * h))
        (𝓝[>] (0 : ℝ)) (𝓝 (B + ν.real univ * ((L : ℝ) * 0))) := hR.continuousWithinAt
    rwa [mul_zero, mul_zero, add_zero] at hLimit
  exact le_of_tendsto_of_tendsto hLeft hRight (hSmall.mono fun h hh => hStep h hh)

end WP.Geometry.Classical
