import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistLog

/-! Uniform control of the logarithmic depth on a subdisc containing a separation witness. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Metric Set Filter
open scoped Topology ContDiff ComplexConjugate Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

variable {z w : ℂ} {r : ℝ} {f g : ℂ → ℂ}

theorem waist_harnack (hr : 0 < r)
    (hd : DifferentiableOn ℂ g (ball z (2 * r)))
    (hi : ∀ w ∈ ball z (2 * r), 0 < (g w).im) (hw : w ∈ ball z (r / 2)) :
    (g w).im ≤ 3 * (g z).im := by
  let a := g z
  have hz : z ∈ ball z (2 * r) := mem_ball_self (by positivity)
  have ha : 0 < a.im := hi z hz
  have hn (w : ℂ) (hw : w ∈ ball z (2 * r)) : g w - conj a ≠ 0 := by
    intro h
    have he := congrArg Complex.im (sub_eq_zero.mp h)
    rw [Complex.conj_im] at he
    linarith only [he, hi w hw, ha]
  let f := (fun w => g w - a) / (fun w => g w - conj a)
  have hf : DifferentiableOn ℂ f (ball z (2 * r)) :=
    (hd.sub_const _).div (hd.sub_const _) hn
  have hb : ∀ w ∈ ball z (2 * r), ‖f w‖ ≤ 1 := by
    intro w hw
    simp only [f, Pi.div_apply, norm_div]
    rw [div_le_iff₀ (norm_pos_iff.mpr (hn w hw)), one_mul,
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im]
    nlinarith only [mul_pos (hi w hw) ha]
  have hu := ComplexEtale.Brody.oscillation hr hf hb w
    (ball_subset_ball (by linarith : r / 2 ≤ r) hw)
  have he : f z = 0 := by simp [f,a]
  rw [he,dist_zero_right] at hu
  have hl : ‖f w‖ ≤ 1 / 2 := by
    refine hu.trans ?_
    rw [one_div,inv_mul_le_iff₀ hr]
    linarith [mem_ball.mp hw]
  have hn' := hn w (ball_subset_ball (by linarith : r / 2 ≤ 2 * r) hw)
  rw [show f w = (g w - a) / (g w - conj a) from rfl,norm_div,
    div_le_iff₀ (norm_pos_iff.mpr hn')] at hl
  have hi' := (Complex.im_le_norm (g w - a))
  rw [Complex.sub_im] at hi'
  have hc : ‖a - conj a‖ = 2 * a.im := by
    rw [Complex.sub_conj,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ 2 * a.im)]
  have hs := dist_triangle (g w) a (conj a)
  simp only [dist_eq_norm] at hs
  change _ ≤ 3 * a.im
  linarith

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
