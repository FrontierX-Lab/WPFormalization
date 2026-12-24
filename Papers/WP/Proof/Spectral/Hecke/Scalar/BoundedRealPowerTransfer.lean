import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A bounded power preserves the deterministic additive error before
taking the WP expectation. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.LiteralCutTransplant

open Set MeasureTheory Real

private theorem rpow_le_add_error_of_le_add {x y p e : ℝ}
    (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hp : 1≤p) (he : 0≤e) (h : x≤y+e) :
    x^p≤y^p+p*e := by
  have hp₀ : 0<p := zero_lt_one.trans_le hp
  by_cases hxy : x≤y
  · exact (rpow_le_rpow hx.1 hxy hp₀.le).trans (le_add_of_nonneg_right (mul_nonneg hp₀.le he))
  have hyx : y≤x := le_of_not_ge hxy
  have hderiv (z : ℝ) (_ : z∈Icc y x) :
      HasDerivWithinAt (fun t : ℝ => t^p) (p*z^(p-1)) (Icc y x) z :=
    (Real.hasDerivAt_rpow_const (Or.inr hp)).hasDerivWithinAt
  have hbound (z : ℝ) (hz : z∈Ico y x) : ‖p*z^(p-1)‖≤p := by
    have hz₀ : 0≤z := hy.1.trans hz.1
    have hz₁ : z≤1 := hz.2.le.trans hx.2
    rw [Real.norm_of_nonneg (mul_nonneg hp₀.le (rpow_nonneg hz₀ _))]
    exact mul_le_of_le_one_right hp₀.le (rpow_le_one hz₀ hz₁ (sub_nonneg.mpr hp))
  have hL := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound x (right_mem_Icc.mpr hyx)
  have hm : x^p-y^p≤p*e := (le_abs_self _).trans
    (hL.trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr h) hp₀.le))
  linarith only [hm]

/-- A uniform additive deficit error on a probability space costs at most
p * e in the power moment for p ≥ 1 and both deficits bounded by one. -/
theorem bounded_probability_rpow_le_add_of_le_add {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F G : Ω → ℝ) (p e : ℝ)
    (hF : Measurable F) (hG : Measurable G) (hp : 1≤p) (he : 0≤e)
    (hFn : ∀ x, F x∈Icc (0:ℝ) 1) (hGn : ∀ x, G x∈Icc (0:ℝ) 1)
    (hCompare : ∀ x, F x≤G x+e) :
    (∫ x, F x^p ∂μ)≤(∫ x, G x^p ∂μ)+p*e := by
  have hp₀ : 0<p := zero_lt_one.trans_le hp
  have hInt (U : Ω → ℝ) (hU : Measurable U) (hBound : ∀ x, U x∈Icc (0:ℝ) 1) :
      Integrable (fun x => U x^p) μ := by
    refine (integrable_const (1:ℝ)).mono' (hU.pow_const p).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (rpow_nonneg (hBound x).1 _)]
      exact rpow_le_one (hBound x).1 (hBound x).2 hp₀.le
  have hI := integral_mono (hInt F hF hFn) ((hInt G hG hGn).add (integrable_const (p*e)))
    (fun x => rpow_le_add_error_of_le_add (hFn x) (hGn x) hp he (hCompare x))
  change (∫ x, F x^p ∂μ)≤∫ x, G x^p+p*e ∂μ at hI
  rwa [integral_add (hInt G hG hGn) (integrable_const (p*e)),integral_const,
    measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hI

end WP.V5.Stage1.LiteralCutTransplant
