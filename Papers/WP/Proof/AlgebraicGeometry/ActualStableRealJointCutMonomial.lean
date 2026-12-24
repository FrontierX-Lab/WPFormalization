import Papers.WP.Proof.Local.GenuineCutModuli.ActualFourMarkedBoundaryMoments

/-! Power weights on the positive cuff with an arbitrary logarithmic shift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set WP.V5.GenuineChildCut

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments

theorem cont (a : ℝ) : Continuous (fourMarkedGapLogarithm a) := by
  have h : Continuous (fun t : ℝ => 1 + Real.exp ((a - t) / 2)) := by fun_prop
  exact h.log (fun _ => (add_pos one_pos (Real.exp_pos _)).ne')

theorem mono (n : ℕ) (a : ℝ) :
    IntegrableOn (fun t => t ^ n * fourMarkedGapLogarithm a t) (Ioi (0 : ℝ)) := by
  have h : IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-(1 / 2) * t)) (Ioi 0) := by
    simpa only [Real.rpow_one,Real.rpow_natCast] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := (n : ℝ)) (p := 1) (b := 1 / 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num) (by norm_num)
  refine Integrable.mono' (h.const_mul (Real.exp (a / 2)))
    ((continuous_id.pow n).mul (cont a)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 ≤ t := (mem_Ioi.mp ht).le
  have hl : 0 ≤ fourMarkedGapLogarithm a t :=
    Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le)
  have hle : fourMarkedGapLogarithm a t ≤ Real.exp (a / 2) * Real.exp (-(1 / 2) * t) := by
    rw [← Real.exp_add, show a / 2 + -(1 / 2) * t = (a - t) / 2 by ring]
    unfold fourMarkedGapLogarithm
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht' n) hl)]
  exact (mul_le_mul_of_nonneg_left hle (pow_nonneg ht' n)).trans (le_of_eq (by ring))

def moment (n : ℕ) (a : ℝ) := ∫ t in Ioi (0 : ℝ), t ^ n * fourMarkedGapLogarithm a t

def shift (n : ℕ) (a t : ℝ) := (t + a) ^ n * fourMarkedGapLogarithm 0 t

theorem shift_cont (n : ℕ) (a : ℝ) : Continuous (shift n a) :=
  ((continuous_id.add continuous_const).pow n).mul (cont 0)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments
