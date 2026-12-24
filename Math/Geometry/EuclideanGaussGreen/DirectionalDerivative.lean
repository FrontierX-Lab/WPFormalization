import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace WP.Geometry.Classical

/-- Dominated convergence for the actual horizontal finite difference in an
arbitrary set. The constant dominates all differences at shifts h in (0,1]. -/
theorem tendsto_integral_horizontal_difference (E : Set ℂ) (φ : ℂ → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    {L : ℝ≥0} (hLip : LipschitzWith L φ) :
    Tendsto (fun h : ℝ => ∫ z in E, (φ (z + (h : ℂ)) - φ z) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ z in E, fderiv ℝ φ z 1)) := by
  let K := Metric.cthickening 1 (tsupport φ)
  let b : ℂ → ℝ := K.indicator (fun _ => (L : ℝ))
  have hK : IsCompact K := hφc.cthickening
  have hKclosed : IsClosed K := hK.isClosed
  have hKb : Integrable b volume := by
    apply (integrable_indicator_iff hKclosed.measurableSet).mpr
    exact continuous_const.continuousOn.integrableOn_compact hK
  have hSmall : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h ∈ Ioc 0 1 := by
    have hOne : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), h ≤ 1 := Iic_mem_nhds zero_lt_one
    have hLe : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h ≤ 1 :=
      hOne.filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hLe] with h hh h₁
    exact ⟨hh, h₁⟩
  have hNonzeroSupport : tsupport φ ⊆ K := Metric.self_subset_cthickening _
  have hDist {h : ℝ} (hh : 0 ≤ h) (z : ℂ) : dist (z + (h : ℂ)) z = h := by
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
  refine tendsto_integral_filter_of_dominated_convergence b ?_ ?_ (hKb.mono_measure
    Measure.restrict_le_self) ?_
  · exact Filter.Eventually.of_forall fun h =>
      ((hφ.continuous.comp (continuous_id.add continuous_const)).sub hφ.continuous).div_const h
        |>.aestronglyMeasurable
  · filter_upwards [hSmall] with h hh
    exact Filter.Eventually.of_forall fun z => by
      by_cases hz : z ∈ K
      · have hL := hLip.dist_le_mul (z + (h : ℂ)) z
        rw [Real.dist_eq, hDist hh.1.le] at hL
        rw [show b z = L by exact Set.indicator_of_mem hz _, Real.norm_eq_abs, abs_div,
          abs_of_pos hh.1]
        exact (div_le_iff₀ hh.1).mpr hL
      · have hz₀ : φ z = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hz (hNonzeroSupport h))
        have hz₁ : φ (z + (h : ℂ)) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hs
          apply hz
          exact Metric.mem_cthickening_of_dist_le z (z + (h : ℂ)) 1 _ hs
            (by rw [dist_comm, hDist hh.1.le]; exact hh.2)
        simp [b, hz, hz₀, hz₁]
  · exact Filter.Eventually.of_forall fun z => by
      have hLine : HasDerivAt (fun t : ℝ => z + (t : ℂ)) (1 : ℂ) 0 := by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using
          (Complex.ofRealCLM.hasDerivAt (x := 0)).const_add z
      have hDiff : HasFDerivAt φ (fderiv ℝ φ z) (z + ((0 : ℝ) : ℂ)) := by
        rw [Complex.ofReal_zero, add_zero]
        exact (hφ.differentiable (by norm_num) z).hasFDerivAt
      have hd := (hDiff.comp_hasDerivAt (0 : ℝ) hLine).tendsto_slope_zero
      have hFilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
        nhdsWithin_mono _ fun t ht => (show 0 < t from ht).ne'
      simpa only [zero_add, Complex.ofReal_zero, add_zero, Function.comp_apply, smul_eq_mul,
        div_eq_mul_inv, mul_comm] using hd.mono_left hFilter

end WP.Geometry.Classical
