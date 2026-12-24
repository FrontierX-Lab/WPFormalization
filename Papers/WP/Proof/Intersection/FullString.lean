import Papers.WP.Proof.Intersection.GradientString

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

/-- The genus-zero quadratic term of the string equation. -/
def stringQuadratic : TimeSeries := MvPowerSeries.C (1/2) * MvPowerSeries.X 0^2

theorem pderiv_stringQuadratic (k : ℕ) :
    MvPowerSeries.pderiv k stringQuadratic =
      if k = 0 then MvPowerSeries.X 0 else 0 := by
  by_cases hk : k = 0
  · subst k
    simp only [stringQuadratic, Derivation.leibniz, Derivation.leibniz_pow,
      MvPowerSeries.pderiv_C, MvPowerSeries.pderiv_X_self, smul_eq_mul,
      mul_zero, add_zero, ite_true, mul_one]
    norm_num only [nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    have hc : MvPowerSeries.C (1/2 : ℚ) * (2 : TimeSeries) = 1 := by
      have h : (MvPowerSeries.C (1/2 : ℚ) * MvPowerSeries.C (2 : ℚ) : TimeSeries) = 1 := by
        rw [← map_mul]
        norm_num
      simpa only [map_ofNat] using h
    calc
      MvPowerSeries.C (1/2 : ℚ) * (2*MvPowerSeries.X 0) =
          (MvPowerSeries.C (1/2 : ℚ)*2)*MvPowerSeries.X 0 := by ring
      _ = MvPowerSeries.X 0 := by rw [hc, one_mul]
  · simp [stringQuadratic, Derivation.leibniz, smul_eq_mul, hk,
      MvPowerSeries.pderiv_X_of_ne (Ne.symm hk)]

@[simp] theorem coeff_zero_stringQuadratic : MvPowerSeries.coeff 0 stringQuadratic = 0 := by
  simp [stringQuadratic, MvPowerSeries.coeff_zero_eq_constantCoeff]

/-- The full string equation is proved for the constructed actual tau potential,
with no string or Virasoro premise. -/
theorem topologicalTauPotential_string :
    MvPowerSeries.pderiv 0 topologicalTauPotential =
      shiftedTimes (fun k => MvPowerSeries.pderiv k topologicalTauPotential) +
      MvPowerSeries.C (1/2) * MvPowerSeries.X 0^2 := by
  change MvPowerSeries.pderiv 0 topologicalTauPotential =
    shiftedTimes (fun k => MvPowerSeries.pderiv k topologicalTauPotential) + stringQuadratic
  simp only [pderiv_topologicalTauPotential]
  apply MvPowerSeries.pderiv.ext
  · intro k
    rw [pderiv_tauGradient, map_add, pderiv_shiftedTimes,
      pderiv_stringQuadratic, formalTauHessian_symm k 0, tauGradient_string]
    simp only [pderiv_tauGradient]
    congr 2
    exact congrArg shiftedTimes (funext (fun i => formalTauHessian_symm i k))
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_zero_tauGradient, tauLinearCoeff_zero, map_add,
      coeff_zero_shiftedTimes, coeff_zero_stringQuadratic, add_zero]

end WP.Analysis.DifferentialPolynomials
