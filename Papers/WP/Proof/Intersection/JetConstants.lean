import Papers.WP.Proof.Intersection.FirstTauPrimitive
import Mathlib.Algebra.MvPolynomial.PDeriv

noncomputable section
open MvPolynomial
namespace WP.Analysis.DifferentialPolynomials

/-- Partial differentiation in the next jet lowers spatial differentiation. -/
theorem pderiv_dx_commutator (i : ℕ) :
    ⁅MvPolynomial.pderiv (R := ℚ) (i+1), dx⁆ = MvPolynomial.pderiv i := by
  apply MvPolynomial.derivation_ext
  intro j
  simp only [Derivation.commutator_apply, dx_X]
  by_cases hji : j = i
  · subst j
    simp [MvPolynomial.pderiv_X_of_ne (by omega : i ≠ i+1)]
  · have hji' : j+1 ≠ i+1 := by omega
    rw [MvPolynomial.pderiv_X_of_ne hji', MvPolynomial.pderiv_X_of_ne hji]
    by_cases hnext : j = i+1
    · subst j
      simp
    · simp [MvPolynomial.pderiv_X_of_ne hnext]

/-- A zero high partial derivative propagates down through a spatial constant. -/
theorem pderiv_eq_zero_of_dx_eq_zero (p : Jet) (hD : dx p = 0) (i : ℕ) :
    MvPolynomial.pderiv i p = 0 := by
  have hstep (j : ℕ) (hj : MvPolynomial.pderiv (j+1) p = 0) :
      MvPolynomial.pderiv j p = 0 := by
    have h := congrArg (fun D : Derivation ℚ Jet Jet => D p) (pderiv_dx_commutator j)
    simpa only [Derivation.commutator_apply, hD, hj, map_zero, sub_self] using h.symm
  have hdown (n j : ℕ) (hj : MvPolynomial.pderiv (j+n) p = 0) :
      MvPolynomial.pderiv j p = 0 := by
    induction n generalizing j with
    | zero => simpa using hj
    | succ n ih =>
      apply hstep
      apply ih (j+1)
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hj
  let N := max i (p.vars.sup id+1)
  have hN : N ∉ p.vars := by
    intro h
    have hs : N ≤ p.vars.sup id := Finset.le_sup (f := id) h
    dsimp [N] at hs
    omega
  have hz := MvPolynomial.pderiv_eq_zero_of_notMem_vars hN
  apply hdown (N-i) i
  have hiN : i ≤ N := le_max_left _ _
  have he : i+(N-i) = N := by omega
  rw [he]
  exact hz

/-- The only differential polynomials killed by spatial differentiation are constants. -/
theorem eq_constant_of_dx_eq_zero (p : Jet) (hD : dx p = 0) :
    p = C (MvPolynomial.constantCoeff p) := by
  have hps : (p : TimeSeries) = MvPowerSeries.C (MvPolynomial.constantCoeff p) := by
    apply MvPowerSeries.pderiv.ext
    · intro i
      rw [MvPowerSeries.pderiv_coe, pderiv_eq_zero_of_dx_eq_zero p hD,
        MvPowerSeries.pderiv_C]
      simp
    · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        MvPolynomial.coeff_coe, MvPowerSeries.constantCoeff_C]
      rfl
  apply MvPolynomial.coe_injective (R := ℚ) (σ := ℕ)
  simpa only [MvPolynomial.coe_C] using hps

/-- Evaluation at the zero jet fixes the integration constant. -/
theorem eq_zero_of_dx_eq_zero_of_eval_zero (p : Jet) (hD : dx p = 0)
    (h0 : eval (fun _ : ℕ => (0 : ℚ)) p = 0) : p = 0 := by
  rw [eq_constant_of_dx_eq_zero p hD] at h0 ⊢
  simp only [eval_C] at h0
  rw [h0, map_zero]

end WP.Analysis.DifferentialPolynomials
