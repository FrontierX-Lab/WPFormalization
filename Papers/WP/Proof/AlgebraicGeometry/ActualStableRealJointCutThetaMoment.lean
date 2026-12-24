import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPolynomial
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutKernelWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTheta

/-! The thermal moments use exactly the kernel weights of the shifted recursion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments

open Finset

open Leading

theorem kernelWeight_succ (k : ℕ) :
    kernelWeight (k+1) = 4 * ((2 : ℝ) ^ (2*k+1) - 1) * evenZeta k := by
  have h : WP.theta 0 (k+1) = 2 * (1 - (1/2:ℝ)^(2*k+1)) * zs (2*k) :=
    theta_zero_parameter k
  rw [kernelWeight,h,even_zs,div_pow,one_pow]
  have hp : (4:ℝ)^(k+1) = 2 * 2^(2*k+1) := by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,show 2*(k+1) = 2*k+1+1 by omega,
      pow_succ (2:ℝ) (2*k+1),mul_comm]
  rw [hp]
  field_simp
  ring

theorem coeff_kernel (k : ℕ) :
    4 * Moments.coeff (2*k) = (2*k).factorial * kernelWeight (k+1) := by
  rw [Moments.coeff,kernelWeight_succ,show 2*k/2 = k by omega]
  ring

theorem first_kernel (n : ℕ) (a : ℝ) :
    2 * main n a / n.factorial = kernelWeight 0 * M (n+2) a := by
  rw [main,kernelWeight_zero,M,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem next_kernel (k j : ℕ) (hj : j ≤ k) (a : ℝ) :
    2 * (Moments.coeff (2*j) *
      ((a ^ (2*k+1-2*j) - (-a) ^ (2*k+1-2*j)) * (2*k+1).choose (2*j))) /
        (2*k+1).factorial =
      kernelWeight (j+1) * M (2*(k+1-(j+1))+1) a := by
  have ho : Odd (2*k+1-2*j) := ⟨k-j,by omega⟩
  have hh : ((2*k+1).choose (2*j) : ℝ) * (2*j).factorial *
      (2*k+1-2*j).factorial = (2*k+1).factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show 2*j ≤ 2*k+1 by omega)
  rw [ho.neg_pow,M,show 2*(k+1-(j+1))+1 = 2*k+1-2*j by omega]
  field_simp
  rw [← hh]
  linear_combination a ^ (2*k+1-2*j) * (2*k+1).choose (2*j) *
    (2*k+1-2*j).factorial * coeff_kernel j

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments
