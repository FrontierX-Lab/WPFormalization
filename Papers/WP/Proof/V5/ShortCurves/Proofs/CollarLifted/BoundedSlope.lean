import Mathlib

noncomputable section
namespace WP.V5.Stage1.CollarLifted

lemma first_coefficient_zero_of_bounded_linear_inverse (a b K : ℝ)
    (hbound : ∀ x : ℝ, 0 < x → |a*x+b/x| ≤ K) : a = 0 := by
  by_contra ha
  have hapos : 0 < |a| := abs_pos.mpr ha
  let x : ℝ := 1+(|K|+|b|+1)/|a|
  have hx1 : 1 ≤ x := by
    have hq : 0 ≤ (|K|+|b|+1)/|a| := by positivity
    dsimp [x]
    linarith
  have hx : 0 < x := by linarith
  have htail : |b/x| ≤ |b| := by
    rw [abs_div,abs_of_pos hx]
    exact div_le_self (abs_nonneg b) hx1
  have hax : |a| * x ≤ K+|b| := by
    calc
      _ = |a*x| := by rw [abs_mul,abs_of_pos hx]
      _ = |(a*x+b/x)-b/x| := by ring_nf
      _ ≤ |a*x+b/x|+|b/x| := by
        simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (a*x+b/x) 0 (b/x)
      _ ≤ K+|b| := add_le_add (hbound x hx) htail
  have hprod : |a| * x = |a|+|K|+|b|+1 := by
    dsimp [x]
    field_simp [hapos.ne']
    ring
  rw [hprod] at hax
  linarith [le_abs_self K]

lemma coefficients_zero_of_bounded_linear_inverse (a b K : ℝ)
    (hbound : ∀ x : ℝ, 0 < x → |a*x+b/x| ≤ K) : a = 0 ∧ b = 0 := by
  refine ⟨first_coefficient_zero_of_bounded_linear_inverse a b K hbound,?_⟩
  apply first_coefficient_zero_of_bounded_linear_inverse b a K
  intro x hx
  have hb := hbound x⁻¹ (inv_pos.mpr hx)
  simpa only [div_eq_mul_inv,inv_inv,add_comm] using hb

end WP.V5.Stage1.CollarLifted
