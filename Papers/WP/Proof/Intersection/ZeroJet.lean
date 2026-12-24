import Papers.WP.Proof.Intersection.JetConstants

noncomputable section
open MvPolynomial
namespace WP.Analysis.DifferentialPolynomials

abbrev zeroJetEval : Jet →+* ℚ := eval (fun _ : ℕ => (0 : ℚ))

@[simp] theorem zeroJetEval_dx (p : Jet) : zeroJetEval (dx p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.derivation_C]
  | add p q hp hq => simp only [map_add, hp, hq, zero_add]
  | mul_X p i hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul,
      dx_X, zeroJetEval, eval_X, hp, mul_zero, add_zero]

@[simp] theorem zeroJetEval_evolution_dx (p q : Jet) : zeroJetEval (evolution (dx p) q) = 0 := by
  have hX (i : ℕ) : zeroJetEval (evolution (dx p) (X i)) = 0 := by
    rw [evolution_X]
    cases i with
    | zero => exact zeroJetEval_dx _
    | succ i => rw [Function.iterate_succ_apply']; exact zeroJetEval_dx _
  induction q using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.derivation_C]
  | add q r hq hr => simp only [map_add, hq, hr, zero_add]
  | mul_X q i hq =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hq, hX,
      mul_zero, add_zero]

/-- The resolvent has no arbitrary constant densities after its leading one. -/
theorem zeroJetEval_resolventCoefficient (n : ℕ) (hn : 0 < n) :
    zeroJetEval (resolventCoefficient n) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [resolventCoefficient.eq_2]
      have hlow (i : Fin n) : zeroJetEval (resolventCoefficient (i+1)) = 0 :=
        ih (i+1) (by omega) (by omega)
      simp only [map_mul, map_add, map_sub, map_sum, zeroJetEval_dx,
        Function.iterate_succ_apply', Function.iterate_zero_apply, hlow,
        zero_mul, mul_zero, add_zero, sub_zero, Finset.sum_const_zero]
      simp [zeroJetEval]

theorem zeroJetEval_lenardDensity (n : ℕ) (hn : 0 < n) :
    zeroJetEval (lenardDensity n) = 0 := by
  rw [lenardDensity, map_mul, zeroJetEval_resolventCoefficient n hn, mul_zero]

end WP.Analysis.DifferentialPolynomials
