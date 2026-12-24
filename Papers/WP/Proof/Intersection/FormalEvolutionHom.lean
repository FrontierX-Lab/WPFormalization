import Papers.WP.Proof.Intersection.FormalEvolution

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

@[simp] theorem formalEvolution_one (initial : ℕ → ℚ) : formalEvolution initial 1 = 1 := by
  apply MvPowerSeries.pderiv.ext
  · intro k
    rw [pderiv_formalEvolution, Derivation.map_one_eq_zero, formalEvolution_zero,
      MvPowerSeries.pderiv_one]
  · simp only [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_zero_formalEvolution, map_one]

/-- Multiplicativity follows from the differential equations coefficient by coefficient;
no multinomial expansion or existence premise is used. -/
theorem coeff_formalEvolution_mul (initial : ℕ → ℚ) (d : ℕ →₀ ℕ) (p q : Jet) :
    MvPowerSeries.coeff d (formalEvolution initial (p*q)) =
      MvPowerSeries.coeff d (formalEvolution initial p * formalEvolution initial q) := by
  induction d using multiIndex_induction generalizing p q with
  | h0 =>
    rw [coeff_zero_formalEvolution, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul (MvPowerSeries.constantCoeff (σ := ℕ) (R := ℚ))]
    simp only [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_zero_formalEvolution, map_mul]
  | hs d k ih =>
    have h : MvPowerSeries.coeff d (MvPowerSeries.pderiv k (formalEvolution initial (p*q))) =
        MvPowerSeries.coeff d (MvPowerSeries.pderiv k
          (formalEvolution initial p * formalEvolution initial q)) := by
      rw [pderiv_formalEvolution, Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul, formalEvolution_add, map_add, pderiv_formalEvolution,
        ih]
    simp only [MvPowerSeries.coeff_pderiv] at h
    exact (mul_right_cancel₀ (by positivity : (d k : ℚ)+1 ≠ 0)) h

theorem formalEvolution_mul (initial : ℕ → ℚ) (p q : Jet) :
    formalEvolution initial (p*q) = formalEvolution initial p * formalEvolution initial q :=
  MvPowerSeries.ext fun d => coeff_formalEvolution_mul initial d p q

/-- An actual algebra homomorphism realizing all compatible KdV evolutions. -/
def formalEvolutionHom (initial : ℕ → ℚ) : Jet →ₐ[ℚ] TimeSeries where
  toFun := formalEvolution initial
  map_zero' := formalEvolution_zero initial
  map_one' := formalEvolution_one initial
  map_add' := formalEvolution_add initial
  map_mul' := formalEvolution_mul initial
  commutes' a := by
    rw [Algebra.algebraMap_eq_smul_one, formalEvolution_smul, formalEvolution_one,
      Algebra.algebraMap_eq_smul_one]

@[simp] theorem formalEvolutionHom_apply (initial : ℕ → ℚ) (p : Jet) :
    formalEvolutionHom initial p = formalEvolution initial p := rfl

end WP.Analysis.DifferentialPolynomials
