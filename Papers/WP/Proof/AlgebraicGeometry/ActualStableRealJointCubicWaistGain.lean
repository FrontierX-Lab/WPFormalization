import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistUniform

/-! A vanishing horizontal average improves the bound by one power of the short period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Metric Set Filter
open scoped Topology ContDiff ComplexConjugate Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

variable {z w : ℂ} {r : ℝ} {f g : ℂ → ℂ}

open MeasureTheory
variable {L B : ℝ}

theorem period_gain (hr : 0 < r) (hL : 0 < L) (hs : L < r)
    (hf : DifferentiableOn ℂ f (ball z (2 * r)))
    (hb : ∀ y ∈ ball z (2 * r), ‖f y‖ ≤ B)
    (hp : (∫ t in (0 : ℝ)..L, f (z + t)) = 0) :
    ‖f z‖ ≤ B * (L / r) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb z (mem_ball_self (by positivity)))
  have ht (t : ℝ) (h : t ∈ Icc 0 L) : dist (z + t) z = t := by
    rw [dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg h.1]
  have hc (t : ℝ) (h : t ∈ Icc 0 L) : z + (t : ℂ) ∈ ball z r :=
    mem_ball.mpr ((ht t h).trans_lt (h.2.trans_lt hs))
  have hi : IntervalIntegrable (fun t : ℝ => f (z + t)) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hL.le]
    exact hf.continuousOn.comp
      (continuous_const.add Complex.continuous_ofReal).continuousOn
      (fun t h => ball_subset_ball (by linarith : r ≤ 2 * r) (hc t h))
  have hh (t : ℝ) (h : t ∈ uIoc 0 L) :
      ‖f (z + t) - f z‖ ≤ B / r * L := by
    rw [uIoc_of_le hL.le] at h
    have hm : t ∈ Icc 0 L := Ioc_subset_Icc_self h
    have hl := ComplexEtale.Brody.oscillation hr hf hb _ (hc t hm)
    rw [dist_eq_norm,ht t hm] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left h.2 (by positivity))
  have hu := intervalIntegral.norm_integral_le_of_norm_le_const hh
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,hp,
    intervalIntegral.integral_const,sub_zero,zero_sub,norm_neg,norm_smul,
    Real.norm_of_nonneg hL.le,abs_of_pos hL] at hu
  apply le_of_mul_le_mul_left _ hL
  convert hu using 1
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
