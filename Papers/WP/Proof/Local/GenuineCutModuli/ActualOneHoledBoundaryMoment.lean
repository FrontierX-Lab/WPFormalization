import Papers.WP.Proof.Local.GenuineCutModuli.ActualFourMarkedBoundaryMoments
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The scalar integral of the physical one-holed-torus gap, including
the zero-length cusp. This part does not need the orbit disintegration. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.GenuineChildCut.OneBoundary

/-- The original boundary kernel sees the one retained cuff twice,
with its exact orientation factor one half. -/
def originalOneHoledHalfGap (L t : ℝ) : ℝ :=
  fourMarkedNormalizedGap L 0 (2 * t) / 2

theorem original_one_holed_halfGap_length_moment (L : ℝ) (hL : 0 ≤ L) :
    (∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (originalOneHoledHalfGap L t) * ENNReal.ofReal t).toReal =
      Real.pi ^ 2 / 12 + L ^ 2 / 48 := by
  have hScale := integral_comp_mul_left_Ioi
    (fun z : ℝ => z * fourMarkedNormalizedGap L 0 z) 0 (b := 2) (by norm_num)
  simp only [mul_assoc, mul_zero, smul_eq_mul, integral_const_mul,
    fourMarkedNormalizedGap_firstMoment] at hScale
  have hMoment : (∫ t in Ioi (0 : ℝ), t * originalOneHoledHalfGap L t) =
      Real.pi ^ 2 / 12 + L ^ 2 / 48 := by
    simp only [originalOneHoledHalfGap, ← mul_div_assoc, integral_div]
    linarith
  have hMeas : Measurable (fun t : ℝ => t * originalOneHoledHalfGap L t) :=
    measurable_id.mul (((fourMarkedNormalizedGap_measurable L 0).comp
      (measurable_const.mul measurable_id)).div_const _)
  have hNonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t : ℝ => t * originalOneHoledHalfGap L t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg ht.le (div_nonneg (fourMarkedNormalizedGap_nonneg L 0 _ hL) (by norm_num))
  rw [← hMoment, integral_eq_lintegral_of_nonneg_ae hNonneg hMeas.aestronglyMeasurable]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [ENNReal.ofReal_mul ht.le, mul_comm]

end WP.V5.GenuineChildCut.OneBoundary
