import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutThetaKernel

/-! Exact zero-parameter dilaton coefficients in the positive recursion. -/
noncomputable section
set_option autoImplicit false
namespace WP.Coefficients.MZ

open Finset WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments

/-- The positive kernel for inserting an extra cusp, after multiplication by π². -/
def insertKernel (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    (-Real.pi ^ 2) ^ n / (2*n).factorial * (-(2:ℝ)^(2*n)) * bernoulli (2*n)

private theorem half_sum (n : ℕ) :
    ∑ i ∈ range (2*n+1+1), (2:ℚ)^i * bernoulli i * (2*n+1).choose i = 0 := by
  have h := bernoulli_half n
  rw [Polynomial.bernoulli, Polynomial.eval_finsetSum] at h
  have h' := congrArg (fun x : ℚ => 2^(2*n+1) * x) h
  rw [mul_zero, mul_sum] at h'
  refine Eq.trans (sum_congr rfl fun i hi => ?_) h'
  have hh := mem_range.mp hi
  rw [Polynomial.eval_monomial, div_pow, one_pow]
  have hpow : (2:ℚ)^(2*n+1) = 2^i * 2^(2*n+1-i) :=
    by rw [← pow_add,show i + (2*n+1-i) = 2*n+1 by omega]
  rw [hpow]
  field_simp

private theorem eta_sum (n : ℕ) :
    ∑ i ∈ range (n+1), (if i=0 then (0:ℝ) else
      (-(2:ℝ)^(2*i)) * bernoulli (2*i) * (2*n+1).choose (2*i)) = -2*n := by
  let f (i : ℕ) : ℚ := -(2:ℚ)^i * bernoulli i * (2*n+1).choose i
  have h : ∑ i ∈ range (2*n+1+1), f i = 0 := by
    simp only [f, neg_mul, sum_neg_distrib, half_sum, neg_zero]
  let g (i : ℕ) := if i=0 ∨ i=1 then 0 else f i
  have he (j : ℕ) : g (2*j+1) = 0 := by
    rcases j with _|j
    · norm_num [g]
    simp [g, f, bernoulli_eq_zero_of_odd (show Odd (2*(j+1)+1) from ⟨j+1,rfl⟩) (by omega)]
  have heq : ∑ i ∈ range (2*n+1+1), g i = -2*(n:ℚ) := by
    rw [sum_range_succ', sum_range_succ'] at h ⊢
    have hg (j : ℕ) : g (j+1+1) = f (j+1+1) := by simp [g]
    simp only [hg]
    norm_num [g, f] at h ⊢
    linarith
  rw [show 2*n+1+1 = 2*(n+1) by omega,sum_even _ _ he] at heq
  have he' (i : ℕ) : g (2*i) = if i=0 then 0 else f (2*i) := by
    simp only [g, show 2*i = 0 ↔ i = 0 by omega, show 2*i ≠ 1 by omega, or_false]
  simp only [he', f] at heq
  have hc := congrArg (fun x : ℚ => (x : ℝ)) heq
  push_cast at hc
  simpa only [apply_ite (fun x : ℚ => (x : ℝ)), Rat.cast_zero, Rat.cast_mul,
    Rat.cast_neg, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast] using hc

private theorem insert_product (n i : ℕ) (hi : i ≤ n) :
    insertKernel i * realCoeff (barK 0) (n-i) =
      (-Real.pi ^ 2) ^ n / (2*n+1).factorial *
        (if i=0 then (0:ℝ) else (-(2:ℝ)^(2*i)) * bernoulli (2*i) *
          (2*n+1).choose (2*i)) := by
  by_cases hz : i = 0
  · simp [insertKernel, hz]
  have he : ((2*n+1).choose (2*i) : ℝ) * (2*i).factorial *
      (2*(n-i)+1).factorial = (2*n+1).factorial := by
    rw [show 2*(n-i)+1 = 2*n+1-2*i by omega]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show 2*i ≤ 2*n+1 by omega)
  rw [insertKernel, ite_eq_right hz, ite_eq_right hz, kernel_at_zero]
  have hp : (-Real.pi ^ 2)^i * (-Real.pi ^ 2)^(n-i) = (-Real.pi ^ 2)^n := by
    rw [← pow_add,Nat.add_sub_of_le hi]
  field_simp
  rw [← hp, ← he]
  ring

theorem insert_convolution (n : ℕ) :
    ∑ i ∈ range (n+1), insertKernel i * realCoeff (barK 0) (n-i) =
      if 1 ≤ n then Real.pi ^ 2 * dilatonCoeff 0 n else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · norm_num [insertKernel]
  rw [sum_congr rfl (fun i (hi : i ∈ range (n+1)) =>
    insert_product n i (mem_range_succ_iff.mp hi)), ← mul_sum, eta_sum _,
    ite_eq_left (show 1 ≤ n from hn)]
  rw [← kernel_at_zero, realCoeff_barK_interior _ (ne_of_lt y₀_pos), dilatonCoeff,
    Complex.ofReal_zero, a_zero, iteratedDeriv_X_zero_re _ (by omega),
    iteratedDeriv_X_zero_re _ hn, Nat.add_sub_cancel, r_zero_parameter]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.factorial_succ, Nat.succ_sub_one, pow_succ (-1:ℝ), pow_succ (Real.pi ^ 2 / 2)]
  push_cast
  field_simp

theorem kernel_comparison (n : ℕ) (hn : 2 ≤ n) :
    WP.theta 0 n ≤ insertKernel n ∧ 7 * insertKernel n ≤ 8 * WP.theta 0 n := by
  have he : 2^(2*n) * WP.theta 0 n = (2^(2*n)-2) * insertKernel n := by
    rw [theta_bernoulli, thetaBernoulli, insertKernel, ite_eq_right (by omega : n ≠ 0)]
    ring
  have hp : (8:ℝ) ≤ 2^(2*n) := by
    calc _ = (2:ℝ)^3 := by norm_num
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have ht := piTheta_ge_one 0 ⟨le_rfl, y₀_pos.le⟩ n
  constructor
  · apply (mul_le_mul_iff_right₀ (show 0 < (2:ℝ)^(2*n)-2 by linarith)).mp
    linarith
  apply (mul_le_mul_iff_right₀ (show 0 < (2:ℝ)^(2*n)-2 by linarith)).mp
  nlinarith [mul_nonneg (sub_nonneg.mpr (show (16:ℝ) ≤ 2^(2*n) from
    (show (16:ℝ) = 2^4 by norm_num).le.trans
      (pow_le_pow_right₀ (by norm_num) (by omega)))) (show 0 ≤ WP.theta 0 n by linarith)]

theorem kernel_one : insertKernel 1 = 2 * WP.theta 0 1 ∧ 6 * WP.theta 0 1 = Real.pi ^ 2 := by
  rw [theta_bernoulli, thetaBernoulli, insertKernel]
  norm_num [bernoulli_two]
  constructor <;> ring

end WP.Coefficients.MZ
