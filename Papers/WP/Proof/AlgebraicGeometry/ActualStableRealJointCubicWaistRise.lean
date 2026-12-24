import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistRemainder

/-! Across the centre of a short cylinder the signed main term dominates the analytic remainder. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Metric Set Filter
open scoped Topology ContDiff ComplexConjugate Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

variable {z w : ℂ} {r : ℝ} {f g : ℂ → ℂ}

local notation "τ" => (2 * (π : ℂ) * Complex.I)
variable {L : ℝ} {k : ℤ}

theorem waist_log_rise (hr : 0 < r) (hL : 0 < L)
    (hk : k = 1 ∨ k = -1)
    (hf : DifferentiableOn ℂ f (ball 0 r))
    (hb : ∀ y ∈ ball (0 : ℂ) r, L * ‖deriv f y - k * τ / L‖ ≤ 1)
    (hz : z ∈ ball (0 : ℂ) (r / 8)) (hw : w ∈ ball (0 : ℂ) (3 * r / 4))
    (hy : w.im = k * (r / 2)) :
    r ≤ L * ((f z).re - (f w).re) := by
  let F := fun y => f y - k * τ / L * y
  have hd (y : ℂ) (h : y ∈ ball (0 : ℂ) r) :
      HasDerivAt F (deriv f y - k * τ / L) y := by
    have hu := (hf.differentiableAt (isOpen_ball.mem_nhds h)).hasDerivAt.sub
      ((hasDerivAt_id' y).const_mul ((k : ℂ) * τ / L))
    rw [mul_one] at hu
    exact hu
  have he (y : ℂ) (h : y ∈ ball (0 : ℂ) r) : ‖deriv F y‖ ≤ 1 / L := by
    rw [(hd y h).deriv,le_div_iff₀ hL,mul_comm]
    exact hb y h
  have hs := (convex_ball (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (fun y h => (hd y h).differentiableAt) he
    (ball_subset_ball (by linarith : 3 * r / 4 ≤ r) hw)
    (ball_subset_ball (by linarith : r / 8 ≤ r) hz)
  have hm : ‖z - w‖ ≤ r := by
    linarith [norm_sub_le z w,mem_ball_zero_iff.mp hz,mem_ball_zero_iff.mp hw]
  have hc := (Complex.abs_re_le_norm (F z - F w)).trans
    (hs.trans (mul_le_mul_of_nonneg_left hm (by positivity)))
  have ha := (abs_le.mp hc).1
  have hi (y : ℂ) : (F y).re = (f y).re + (k : ℝ) * (2 * π) * y.im / L := by
    rw [show F y = f y - (k : ℂ) * τ / L * y from rfl]
    simp only [div_eq_mul_inv,← Complex.ofReal_inv]
    simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,Complex.I_re,Complex.I_im,
      Complex.re_ofNat,Complex.im_ofNat]
    ring
  rw [Complex.sub_re,hi,hi,hy] at ha
  have hm' := Complex.abs_im_le_norm z
  have hz' : |z.im| < r / 8 := hm'.trans_lt (mem_ball_zero_iff.mp hz)
  have hb' := mul_le_mul_of_nonneg_left ha hL.le
  have hp : 3 * r ≤ π * r := mul_le_mul_of_nonneg_right Real.pi_gt_three.le hr.le
  rcases hk with rfl|rfl
  · push_cast at hb'
    field_simp at hb'
    linarith [mul_lt_mul_of_pos_left (abs_lt.mp hz').2 Real.pi_pos]
  push_cast at hb'
  field_simp at hb'
  linarith [mul_lt_mul_of_pos_left (abs_lt.mp hz').1 Real.pi_pos]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
