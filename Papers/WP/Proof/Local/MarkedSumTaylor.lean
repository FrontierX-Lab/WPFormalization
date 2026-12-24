import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! A one-step even moment bound retaining the linear term. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.OrdinaryOffspring.SpatialSum

theorem pow_dom (x : ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    |x| ^ b ≤ |x| ^ a + |x| ^ c := by
  rcases le_total |x| 1 with h|h
  · exact (pow_le_pow_of_le_one (abs_nonneg _) h hab).trans
      (le_add_of_nonneg_right (by positivity))
  exact (pow_le_pow_right₀ h hbc).trans (le_add_of_nonneg_left (by positivity))

theorem taylor_upper (x y : ℝ) (n : ℕ) (hn : Even (n + 2)) :
    1 + |x + y| ^ (n+2) ≤
      (1 + |x| ^ (n+2)) + ((n+2 : ℕ) : ℝ) * x ^ (n+1) * y +
        (1 + |x| ^ (n+2)) * 2 ^ (n+2) * (|y| ^ 2 + |y| ^ (n+2)) := by
  let C := (1 + |x| ^ (n+2)) * (|y| ^ 2 + |y| ^ (n+2))
  have hC : 0 ≤ C := by unfold C; positivity
  have hs : ∑ i ∈ Finset.range (n+1),
      y ^ (i+1+1) * x ^ (n+2-(i+1+1)) * ((n+2).choose (i+1+1) : ℝ) ≤
      C * 2 ^ (n+2) := by
    have h2 : (2:ℝ)^(n+2) = ∑ i ∈ Finset.range (n+2+1), ((n+2).choose i : ℝ) := by
      simpa [one_add_one_eq_two] using add_pow (1:ℝ) 1 (n+2)
    conv_rhs => rw [h2,Finset.sum_range_succ',Finset.sum_range_succ',mul_add,mul_add,
      Finset.mul_sum]
    refine le_trans ?_ ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hi' := Finset.mem_range.mp hi
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_pow,abs_pow,mul_comm]
    have hx := pow_dom x (Nat.zero_le (n+2-(i+1+1))) (Nat.sub_le _ _)
    rw [pow_zero] at hx
    exact mul_le_mul hx (pow_dom y (by omega) (by omega)) (by positivity) (by positivity)
  rw [hn.pow_abs,add_comm x y,add_pow,Finset.sum_range_succ',Finset.sum_range_succ']
  simp only [Nat.zero_add,Nat.choose_one_right,Nat.choose_zero_right,Nat.cast_one,pow_zero,pow_one,
    one_mul,mul_one,Nat.sub_zero,show n+2-1=n+1 by omega]
  rw [← hn.pow_abs x]
  unfold C at hs
  linarith only [hs]

end WP.V5.Brownian.BC.OrdinaryOffspring.SpatialSum
