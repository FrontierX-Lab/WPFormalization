import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGap

/-! Laplace evaluation of each power-weighted term of the logarithmic expansion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set WP.V5.GenuineChildCut

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments

def summand (n : ℕ) (c : ℝ) (i : ℕ) (z : ℝ) :=
  z ^ n * (Real.exp ((-c * (i + 1 : ℝ)) * z) / (i + 1 : ℝ))

theorem laplace (n : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ z in Ioi (0 : ℝ), z ^ n * Real.exp (-b * z)) = n.factorial / b ^ (n+1) := by
  let f := fun x : ℝ => Real.exp (-x) * x ^ n
  have e : (∫ x in Ioi (0 : ℝ), f x) = n.factorial := by
    have h := Real.Gamma_eq_integral (by positivity : 0 < (n : ℝ) + 1)
    rw [Real.Gamma_nat_eq_factorial] at h
    simpa only [add_sub_cancel_right,Real.rpow_natCast] using h.symm
  have he : (fun z : ℝ => z ^ n * Real.exp (-b * z)) =
      fun z : ℝ => f (b*z) / b ^ n := by
    funext z
    unfold f
    rw [mul_pow,neg_mul]
    field_simp
  rw [he,integral_div,integral_comp_mul_left_Ioi f 0 hb,mul_zero,e,smul_eq_mul,pow_succ]
  field_simp

theorem summand_integral (n : ℕ) {c : ℝ} (hc : 0 < c) (i : ℕ) :
    (∫ z in Ioi (0 : ℝ), summand n c i z) =
      n.factorial / c ^ (n+1) * (1 / (i + 1 : ℝ) ^ (n+2)) := by
  simp only [summand,← mul_div_assoc]
  rw [show -c * ((i : ℝ) + 1) = -(c * (i+1 : ℝ)) by ring,integral_div,
    laplace n (by positivity : 0 < c * (i+1 : ℝ)),mul_pow,
    show (i + 1 : ℝ) ^ (n+2) = (i + 1 : ℝ) ^ (n+1) * (i + 1 : ℝ) by ring]
  field_simp

theorem summand_sum (n : ℕ) {c : ℝ} (hc : 0 < c) {z : ℝ} (hz : 0 < z) :
    HasSum (fun i : ℕ => summand n c i z) (z ^ n * -Real.log (1 - Real.exp (-c * z))) := by
  have h : |Real.exp (-c * z)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hz
  convert (Real.hasSum_pow_div_log_of_abs_lt_one h).mul_left (z ^ n) using 1
  funext i
  unfold summand
  rw [← Real.exp_nat_mul,Nat.cast_add_one]
  ring_nf

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments
