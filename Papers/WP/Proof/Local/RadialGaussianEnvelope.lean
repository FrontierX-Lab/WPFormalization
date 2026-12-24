import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The integrable inverse-square-root majorant for a single bridge coordinate. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped Topology ENNReal NNReal unitInterval

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

/-- Density majorant away from a zero variance. -/
def invRoot (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt |x|)⁻¹

theorem measurable_invRoot : Measurable invRoot := by unfold invRoot; fun_prop

theorem invRoot_anti {x y : ℝ} (hx : 0 < |x|) (h : |x| ≤ |y|) : invRoot y ≤ invRoot x :=
  ENNReal.ofReal_le_ofReal (inv_anti₀ (Real.sqrt_pos.mpr hx) (Real.sqrt_le_sqrt h))

theorem invRoot_integrable :
    IntegrableOn (fun x : ℝ => (Real.sqrt |x|)⁻¹) (Icc (-1) 1) := by
  have hp : IntegrableOn (fun x : ℝ => (Real.sqrt |x|)⁻¹) (Icc 0 1) := by
    have h := (intervalIntegrable_iff_integrableOn_Icc_of_le (zero_le_one : (0:ℝ) ≤ 1)).mp
      (intervalIntegral.intervalIntegrable_rpow' (r := -(1/2:ℝ)) (by norm_num))
    refine h.congr_fun (fun x hx => ?_) measurableSet_Icc
    simp only [abs_of_nonneg hx.1, Real.sqrt_eq_rpow, Real.rpow_neg hx.1]
  have hn : IntegrableOn (fun x : ℝ => (Real.sqrt |x|)⁻¹) (Icc (-1) 0) := by
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hp
    have h := hi.comp_sub_left 0
    simp only [zero_sub, neg_zero, abs_neg] at h
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 0)).mp h.symm
  rw [← Icc_union_Icc_eq_Icc (by norm_num : (-1:ℝ) ≤ 0) zero_le_one]
  exact hn.union hp

def invRootCost : ℝ≥0∞ := ∫⁻ x in Icc (-1 : ℝ) 1, invRoot x

theorem invRootCost_finite : invRootCost ≠ ∞ :=
  (lt_of_le_of_lt (lintegral_ofReal_le_lintegral_enorm _) invRoot_integrable.hasFiniteIntegral).ne

theorem gaussianPDF_invRoot (v : ℝ≥0) (hv : 0 < v) (x : ℝ) :
    gaussianPDF 0 v x ≤ invRoot v := by
  have hv' : 0 < (v : ℝ) := hv
  unfold gaussianPDF gaussianPDFReal invRoot
  rw [abs_of_pos hv']
  apply ENNReal.ofReal_le_ofReal
  have h : (v : ℝ) ≤ 2 * Real.pi * v := by nlinarith [Real.pi_gt_three]
  refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)).trans ?_
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  · exact inv_anti₀ (Real.sqrt_pos.mpr hv') (Real.sqrt_le_sqrt h)

theorem gaussianReal_local (v : ℝ≥0) (hv : 0 < v) (s : Set ℝ) (hs : MeasurableSet s) :
    gaussianReal 0 v s ≤ invRoot v * volume s := by
  rw [gaussianReal_of_var_ne_zero _ hv.ne', withDensity_apply _ hs, ← setLIntegral_const]
  exact lintegral_mono (gaussianPDF_invRoot v hv)

/-- The singular part of the weight is integrated only on the bounded central interval. -/
theorem gaussian_invRoot_bound (v : ℝ≥0) (hv : 0 < v) :
    (∫⁻ x, invRoot x ∂gaussianReal 0 v) ≤ 1 + invRoot v * invRootCost := by
  let A := Icc (-1 : ℝ) 1
  have hA : MeasurableSet A := measurableSet_Icc
  have h (x : ℝ) : invRoot x ≤ 1 + A.indicator invRoot x := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact le_add_self
    · have he : 1 ≤ |x| := le_of_not_ge fun h => hx (abs_le.mp h)
      refine le_trans ?_ le_self_add
      simpa [invRoot] using invRoot_anti (x := 1) (y := x) (by norm_num) (by simpa using he)
  refine (lintegral_mono h).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  apply add_le_add_right
  rw [gaussianReal_of_var_ne_zero _ hv.ne', lintegral_withDensity_eq_lintegral_mul _
    (measurable_gaussianPDF 0 v) (measurable_invRoot.indicator hA)]
  calc
    _ ≤ ∫⁻ x, invRoot v * A.indicator invRoot x :=
      lintegral_mono fun x => mul_le_mul_left (gaussianPDF_invRoot v hv x) _
    _ = _ := by
      rw [lintegral_const_mul _ (measurable_invRoot.indicator hA), lintegral_indicator hA]
      rfl

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
