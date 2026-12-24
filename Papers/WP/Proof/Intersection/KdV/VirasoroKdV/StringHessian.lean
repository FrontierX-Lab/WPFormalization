import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.StringDerivation

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

theorem stringDerivation_weightedTime_succ (i : ℕ) (f : TimeSeries) :
    stringDerivation (weightedTimeDerivative (i+1) f) =
      weightedTimeDerivative (i+1) (stringDerivation f) +
      (2*(i:ℚ)+3) • weightedTimeDerivative i f := by
  simp only [weightedTimeDerivative, Derivation.smul_apply, Derivation.map_smul,
    stringDerivation_pderiv_succ, smul_add, smul_smul]
  congr 1
  congr 1
  simp only [lenardScale_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem stringDerivation_weightedTauHessian_zero_zero :
    stringDerivation (weightedTauHessian 0 0) = 1 := by
  rw [weightedTauHessian_zero_right, stringDerivation_spatial_commute,
    stringDerivation_gradient_zero]
  exact MvPowerSeries.pderiv_X_self

theorem stringDerivation_weightedTauHessian_zero_succ (j : ℕ) :
    stringDerivation (weightedTauHessian 0 (j+1)) =
      (2*(j:ℚ)+3) • weightedTauHessian 0 j := by
  rw [weightedTauHessian, weightedTimeDerivative_zero, stringDerivation_spatial_commute,
    stringDerivation_weightedTauGradient_succ, Derivation.map_smul,
    weightedTauHessian, weightedTimeDerivative_zero]

theorem stringDerivation_weightedTauHessian_succ_succ (i j : ℕ) :
    stringDerivation (weightedTauHessian (i+1) (j+1)) =
      (2*(i:ℚ)+3) • weightedTauHessian i (j+1) +
      (2*(j:ℚ)+3) • weightedTauHessian (i+1) j := by
  rw [weightedTauHessian, stringDerivation_weightedTime_succ,
    stringDerivation_weightedTauGradient_succ, Derivation.map_smul]
  change _ = (2*(i:ℚ)+3) • weightedTimeDerivative i (weightedTauGradient (j+1)) +
    (2*(j:ℚ)+3) • weightedTimeDerivative (i+1) (weightedTauGradient j)
  abel

/-- Exact Hessian string lowering, including the unique constant boundary entry. -/
theorem stringDerivation_weightedTauHessian (i j : ℕ) :
    stringDerivation (weightedTauHessian i j) =
      (if i=0 then 0 else (2*(i:ℚ)+1) • weightedTauHessian (i-1) j) +
      (if j=0 then 0 else (2*(j:ℚ)+1) • weightedTauHessian i (j-1)) +
      (if i=0 ∧ j=0 then 1 else 0) := by
  have hc (k : ℕ) : 2*((k+1:ℕ):ℚ)+1 = 2*(k:ℚ)+3 := by push_cast; ring
  cases i with
  | zero =>
    cases j with
    | zero => simpa using stringDerivation_weightedTauHessian_zero_zero
    | succ j =>
      simpa only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, zero_add, add_zero,
        and_false, hc] using stringDerivation_weightedTauHessian_zero_succ j
  | succ i =>
    cases j with
    | zero =>
      rw [weightedTauHessian_symm, stringDerivation_weightedTauHessian_zero_succ]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        add_zero, false_and, hc]
      rw [weightedTauHessian_symm]
    | succ j =>
      simpa only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_zero,
        false_and, hc] using stringDerivation_weightedTauHessian_succ_succ i j

end WP.Analysis.DifferentialPolynomials
