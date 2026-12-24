import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutThetaKernel

/-! The true zero-parameter kernel coefficients are twice the alternating even zeta values. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments

open Finset

theorem shifted_zeta (k : ℕ) (hk : 0 < k) :
    (∑' i : ℕ, 1 / (i + 1 : ℝ) ^ (2 * k)) =
      (-1 : ℝ) ^ (k+1) * 2 ^ (2*k-1) * Real.pi ^ (2*k) * bernoulli (2*k) /
        (2*k).factorial := by
  have h := hasSum_zeta_nat hk.ne'
  rw [← h.tsum_eq,h.summable.tsum_eq_zero_add]
  simp [Nat.cast_add, hk.ne']

theorem theta_zero_parameter (k : ℕ) :
    WP.theta 0 (k+1) = 2 * (1 - (1/2:ℝ)^(2*k+1)) *
      (∑' i : ℕ, 1 / (i+1:ℝ)^(2*k+2)) := by
  rw [theta_bernoulli,thetaBernoulli,show 2*k+2 = 2*(k+1) by omega,
    shifted_zeta _ (Nat.succ_pos k),show 2*(k+1)-1 = 2*k+1 by omega,
    neg_eq_neg_one_mul (Real.pi ^ 2),mul_pow,← pow_mul,div_pow,one_pow]
  rw [show 2*(k+1) = 2*k+1+1 by omega,pow_succ (2:ℝ) (2*k+1),pow_succ (-1:ℝ) (k+1)]
  field_simp
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments
