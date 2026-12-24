import Papers.WP.Proof.Intersection.Concomitant

noncomputable section
open MvPolynomial
namespace WP.Analysis.DifferentialPolynomials

/-- The actual normalized tau Hessian polynomials. -/
def tauOmega (m n : ℕ) : Jet :=
  C ((lenardScale (m+1) : ℚ)⁻¹ * (lenardScale (n+1) : ℚ)⁻¹ * (1/4)) * tauOmega4 m n

theorem dx_tauOmega (m n : ℕ) :
    dx (tauOmega m n) = kdvEvolution m (lenardDensity (n+1)) := by
  simp only [tauOmega, dx_C_mul, dx_tauOmega4, kdvEvolution, lenardDensity,
    evolution_C_mul_apply, evolution_apply_C_mul]
  apply MvPolynomial.funext
  intro x
  simp
  ring

@[simp] theorem zeroJetEval_tauOmega (m n : ℕ) : zeroJetEval (tauOmega m n) = 0 := by
  rw [tauOmega, map_mul, zeroJetEval_tauOmega4, mul_zero]

/-- Symmetry follows from proven tau symmetry and the fixed zero-jet constant. -/
theorem tauOmega_symm (m n : ℕ) : tauOmega m n = tauOmega n m := by
  apply sub_eq_zero.mp
  apply eq_zero_of_dx_eq_zero_of_eval_zero
  · rw [map_sub, dx_tauOmega, dx_tauOmega]
    simp only [kdvEvolution]
    rw [lenardDensity_tau_symmetry, sub_self]
  · change zeroJetEval (tauOmega m n-tauOmega n m) = 0
    rw [map_sub, zeroJetEval_tauOmega, zeroJetEval_tauOmega, sub_self]

/-- The constructed Hessian agrees with the existing first tau row. -/
theorem tauOmega_zero_left (n : ℕ) : tauOmega 0 n = lenardDensity (n+1) := by
  apply sub_eq_zero.mp
  apply eq_zero_of_dx_eq_zero_of_eval_zero
  · rw [map_sub, dx_tauOmega, kdvEvolution_zero, sub_self]
  · change zeroJetEval (tauOmega 0 n-lenardDensity (n+1)) = 0
    rw [map_sub, zeroJetEval_tauOmega, zeroJetEval_lenardDensity _ (by omega), sub_self]

theorem tauOmega_zero_right (n : ℕ) : tauOmega n 0 = lenardDensity (n+1) := by
  rw [tauOmega_symm, tauOmega_zero_left]

/-- All three indices of the evolved Hessian satisfy the exact integrability relation. -/
theorem tauOmega_closed (k m n : ℕ) :
    kdvEvolution k (tauOmega m n) = kdvEvolution m (tauOmega k n) := by
  apply sub_eq_zero.mp
  apply eq_zero_of_dx_eq_zero_of_eval_zero
  · rw [map_sub]
    have hcomm (j : ℕ) (p : Jet) : dx (kdvEvolution j p) = kdvEvolution j (dx p) :=
      dx_evolution_commute _ _
    rw [hcomm, hcomm, dx_tauOmega, dx_tauOmega,
      kdvEvolution_commute k m, sub_self]
  · change zeroJetEval (kdvEvolution k (tauOmega m n)-kdvEvolution m (tauOmega k n)) = 0
    simp only [map_sub, kdvEvolution, zeroJetEval_evolution_dx, sub_self]

/-- The actual formal Hessian obtained by substituting the normalized solution. -/
def formalTauHessian (m n : ℕ) : TimeSeries :=
  formalEvolutionHom topologicalInitialJet (tauOmega m n)

theorem formalTauHessian_symm (m n : ℕ) : formalTauHessian m n = formalTauHessian n m := by
  simp only [formalTauHessian, tauOmega_symm m n]

theorem formalTauHessian_closed (k m n : ℕ) :
    MvPowerSeries.pderiv k (formalTauHessian m n) =
      MvPowerSeries.pderiv m (formalTauHessian k n) := by
  simp only [formalTauHessian, pderiv_formalEvolutionHom, tauOmega_closed k m n]

theorem formalTauHessian_zero_left (n : ℕ) : formalTauHessian 0 n = firstTauRow n := by
  simp only [formalTauHessian, tauOmega_zero_left, firstTauRow]

theorem formalTauHessian_zero_right (n : ℕ) : formalTauHessian n 0 = firstTauRow n := by
  rw [formalTauHessian_symm, formalTauHessian_zero_left]

end WP.Analysis.DifferentialPolynomials
