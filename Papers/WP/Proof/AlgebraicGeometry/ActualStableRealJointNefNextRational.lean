import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextAfterFour

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

/-- The signed kernel after removing the `(π²/2)^m` factor at deficit `m`. -/
def rationalKernel (n : ℕ) : ℚ :=
  (-1 : ℚ) ^ n / ((n.factorial : ℚ) * oddFactorial n)

def rationalTheta (n : ℕ) : ℚ :=
  PowerSeries.coeff n ((PowerSeries.mk rationalKernel)⁻¹)

theorem rationalKernel_zero : rationalKernel 0 = 1 := by
  norm_num [rationalKernel, show oddFactorial 0 = 1 by decide]

theorem rational_convolution (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), rationalTheta j * rationalKernel (n - j) =
      if n = 0 then 1 else 0 := by
  let p := PowerSeries.mk rationalKernel
  have hp : PowerSeries.constantCoeff p ≠ 0 := by
    simp [p, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, rationalKernel_zero]
  have h := congrArg (PowerSeries.coeff n) (PowerSeries.inv_mul_cancel p hp)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa only [rationalTheta, p, PowerSeries.coeff_mk, PowerSeries.coeff_one] using h

theorem kernel_rational (n : ℕ) :
    realCoeff (barK 0) n = (Real.pi ^ 2 / 2) ^ n * (rationalKernel n : ℝ) := by
  rw [realCoeff_barK_interior 0 y₀_pos.ne, Complex.ofReal_zero, r_zero_parameter,
    iteratedDeriv_X_zero_re _ (by omega), Nat.add_sub_cancel, a_zero, rationalKernel]
  push_cast
  ring

theorem theta_rational (n : ℕ) :
    theta 0 n = (Real.pi ^ 2 / 2) ^ n * (rationalTheta n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let r := Real.pi ^ 2 / 2
    have h := theta_kernel_convolution 0 ⟨le_rfl, y₀_pos.le⟩ n
    have hq : ∑ j ∈ Finset.range (n + 1),
        (rationalTheta j : ℝ) * (rationalKernel (n - j) : ℝ) =
        if n = 0 then (1 : ℝ) else 0 := by
      have hq' := congrArg (Rat.cast (K := ℝ)) (rational_convolution n)
      push_cast at hq'
      simpa only [apply_ite (Rat.cast (K := ℝ)), Rat.cast_one, Rat.cast_zero] using hq'
    have he : r ^ n * (if n = 0 then (1 : ℝ) else 0) =
        if n = 0 then 1 else 0 := by by_cases hn : n = 0 <;> simp [hn]
    have he := (congrArg (r ^ n * ·) hq).trans (he.trans h.symm)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, kernel_rational,
      rationalKernel_zero, Rat.cast_one, pow_zero, one_mul, mul_one, mul_one, mul_add,
      Finset.mul_sum] at he
    have hs : ∑ j ∈ Finset.range n,
        r ^ n * ((rationalTheta j : ℝ) * (rationalKernel (n - j) : ℝ)) =
        ∑ j ∈ Finset.range n, theta 0 j * realCoeff (barK 0) (n - j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih j (Finset.mem_range.mp hj), kernel_rational, mul_mul_mul_comm, ← pow_add,
        Nat.add_sub_of_le (Finset.mem_range.mp hj).le]
    rw [hs] at he
    exact (add_left_cancel he).symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
