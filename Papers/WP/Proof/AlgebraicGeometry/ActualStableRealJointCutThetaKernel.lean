import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutThetaBernoulli
import Papers.WP.Proof.Intersection.ShiftedRecursion
import Papers.WP.Proof.Analysis.RealKernelRoot
import Papers.WP.Proof.Marked.UnmarkedReduction

/-! Invert the actual normalized kernel at parameter zero using centered Bernoulli numbers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments

open Finset

theorem kernel_at_zero (n : ℕ) :
    realCoeff (barK 0) n = (-Real.pi ^ 2) ^ n / (2 * n + 1).factorial := by
  have he : (n.factorial : ℝ) * oddFactorial n * 2 ^ n = ((2*n+1).factorial : ℝ) := by
    exact_mod_cast WP.Analysis.oddFactorial_factorial n
  rw [realCoeff_barK_interior _ (ne_of_lt y₀_pos),Complex.ofReal_zero,
    iteratedDeriv_X_zero_re _ (by omega),Nat.add_sub_cancel,a_zero,mul_one,
    r_zero_parameter,← he,div_pow,neg_eq_neg_one_mul (Real.pi ^ 2),mul_pow]
  field_simp

def thetaBernoulli (n : ℕ) :=
  (-Real.pi ^ 2) ^ n / (2*n).factorial * ((2:ℝ) - 2^(2*n)) * bernoulli (2*n)

theorem kernel_product (n i : ℕ) (hi : i ≤ n) :
    thetaBernoulli i * realCoeff (barK 0) (n - i) =
      (-Real.pi ^ 2) ^ n / (2 * n + 1).factorial *
        (((2:ℝ) - 2^(2*i)) * bernoulli (2*i) * (2*n+1).choose (2*i)) := by
  have he : ((2*n+1).choose (2*i) : ℝ) * (2*i).factorial *
      (2*(n-i)+1).factorial = (2*n+1).factorial := by
    rw [show 2*(n-i)+1 = 2*n+1-2*i by omega]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show 2*i ≤ 2*n+1 by omega)
  rw [thetaBernoulli,kernel_at_zero]
  have hp : (-Real.pi ^ 2)^i * (-Real.pi ^ 2)^(n-i) = (-Real.pi ^ 2)^n := by
    rw [← pow_add,Nat.add_sub_of_le hi]
  field_simp
  rw [← hp,← he]
  ring

theorem bernoulli_convolution (n : ℕ) :
    ∑ i ∈ range (n+1), thetaBernoulli i * realCoeff (barK 0) (n-i) =
      if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · norm_num [thetaBernoulli,kernel_at_zero]
  rw [sum_congr rfl (fun i (hi : i ∈ range (n+1)) =>
    kernel_product n i ((mem_range_succ_iff.mp hi))),← mul_sum,
    even_bernoulli_sum n hn,mul_zero,ite_eq_right hn.ne']

theorem theta_bernoulli (n : ℕ) : WP.theta 0 n = thetaBernoulli n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := (theta_kernel_convolution 0 ⟨le_rfl,y₀_pos.le⟩ n).trans
      (bernoulli_convolution n).symm
    rw [sum_range_succ,sum_range_succ,Nat.sub_self,kernel_at_zero] at h
    have he : ∑ i ∈ range n, WP.theta 0 i * realCoeff (barK 0) (n-i) =
        ∑ i ∈ range n, thetaBernoulli i * realCoeff (barK 0) (n-i) :=
      sum_congr rfl fun i hi => by rw [ih i (mem_range.mp hi)]
    rw [he] at h
    simpa using add_left_cancel h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments
