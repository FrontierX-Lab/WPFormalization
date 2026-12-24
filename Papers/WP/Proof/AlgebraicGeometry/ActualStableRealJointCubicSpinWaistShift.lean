import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistDeck
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.HasPrimitives

/-! Transport the complex period along parallel horizontal segments of the waist cylinder. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set MeasureTheory
open scoped Topology Interval Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Path

theorem waist_exp_ball {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 0 < (waistExp w).im := by
  have hi := (Complex.abs_im_le_norm w).trans_lt (mem_ball_zero_iff.mp hw)
  have hp : 0 < Real.cos w.im :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp hi,Real.pi_gt_three],
      by linarith [abs_lt.mp hi,Real.pi_gt_three]⟩
  rw [waistExp,Complex.mul_I_im,Complex.exp_re]
  exact mul_pos (Real.exp_pos _) hp

def waistShift (u : ℝ) := Complex.log (1 + -(u : ℂ) * Complex.I)

theorem waist_shift_small {u : ℝ} (hu : u ∈ Icc (-(1 / 16) : ℝ) (1 / 16)) :
    waistShift u ∈ ball (0 : ℂ) (1 / 2) := by
  have hh : ‖-(u : ℂ) * Complex.I‖ ≤ 1 / 16 := by
    rw [norm_mul,norm_neg,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs]
    exact abs_le.mpr hu
  apply mem_ball_zero_iff.mpr
  exact (Complex.norm_log_one_add_half_le_self (hh.trans (by norm_num))).trans_lt
    (by linarith)

theorem waist_exp_shift (u r : ℝ) :
    waistExp (waistShift u + r) = waistPlane (u, r) := by
  have hn : 1 + -(u : ℂ) * Complex.I ≠ 0 := fun he => by
    have hh := congrArg Complex.re he
    simp at hh
  rw [waist_exp_add,waistExp,waistShift,Complex.exp_log hn,waist_plane_eq]
  simp only [add_mul,one_mul,mul_assoc,Complex.I_mul_I,mul_neg_one,neg_neg,add_comm]

theorem waist_shift_inside {w : ℂ} (hw : w ∈ ball (0 : ℂ) (1 / 2))
    {r : ℝ} (hr : |r| < 1 / 4) : w + r ∈ ball (0 : ℂ) 1 := by
  apply mem_ball_zero_iff.mpr
  refine (norm_add_le w (r : ℂ)).trans_lt ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  linarith [mem_ball_zero_iff.mp hw]

theorem waist_period_translate {f : ℂ → ℂ} {L : ℝ} (hL : 0 < L) (hS : L < 1 / 4)
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hp : ∀ z ∈ ball (0 : ℂ) (1 / 2), f (z + L) = f z)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) (1 / 2)) :
    (∫ r in (0 : ℝ)..L, f (w + r)) = ∫ r in (0 : ℝ)..L, f r := by
  obtain ⟨F,hF⟩ := hf.isExactOn_ball
  have h₀ : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 2) := mem_ball_self (by norm_num)
  have hs : |L| < 1 / 4 := by rwa [abs_of_pos hL]
  let G := fun z => F (z + L) - F z
  have hg (z : ℂ) (hz : z ∈ ball (0 : ℂ) (1 / 2)) : HasDerivAt G 0 z := by
    have h₁ := hF _ (waist_shift_inside hz hs)
    have h₂ := hF z (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hz)
    have h := (h₁.comp z ((hasDerivAt_id' z).add_const (L : ℂ))).sub h₂
    rw [mul_one,hp z hz,sub_self] at h
    exact h
  have he : G w = G 0 := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) (1 / 2)).isPreconnected
    (fun z hz => (hg z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hg z hz).deriv) hw h₀
  have hh (z : ℂ) (hz : z ∈ ball (0 : ℂ) (1 / 2)) :
      (∫ r in (0 : ℝ)..L, f (z + r)) = G z := by
    have ha (r : ℝ) (hr : r ∈ uIcc 0 L) : z + r ∈ ball (0 : ℂ) 1 := by
      rw [uIcc_of_le hL.le] at hr
      exact waist_shift_inside hz ((abs_of_nonneg hr.1).trans_lt (hr.2.trans_lt hS))
    have hd (r : ℝ) (hr : r ∈ uIcc 0 L) :
        HasDerivAt (fun t : ℝ => F (z + t)) (f (z + r)) r := by
      have ht := (hF _ (ha r hr)).comp (r : ℂ) ((hasDerivAt_id' (r : ℂ)).const_add z)
      rw [mul_one] at ht
      exact ht.comp_ofReal
    have hi : ContinuousOn (fun r : ℝ => f (z + r)) (uIcc 0 L) :=
      hf.continuousOn.comp (continuous_const.add Complex.continuous_ofReal).continuousOn ha
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi.intervalIntegrable,
      Complex.ofReal_zero,add_zero]
  rw [hh w hw,he,← hh 0 h₀]
  simp

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Path
