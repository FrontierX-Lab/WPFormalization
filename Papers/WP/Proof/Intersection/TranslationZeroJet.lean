import Papers.WP.Proof.Intersection.ShiftedTimesDerivative

noncomputable section
open MvPolynomial
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

@[simp] theorem zeroJetEval_translation_resolvent (n : ℕ) :
    zeroJetEval (evolution 1 (resolventCoefficient n)) = if n = 1 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [resolventCoefficient_translation]
    by_cases hn : n = 0
    · subst n; simp
    · rw [map_mul, zeroJetEval_resolventCoefficient n (by omega), mul_zero]
      simp [hn]

theorem zeroJetEval_translation_product (i j : ℕ) (hij : 2 ≤ i+j) :
    zeroJetEval (evolution 1 (resolventCoefficient i*resolventCoefficient j)) = 0 := by
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul,
    zeroJetEval_translation_resolvent]
  by_cases hi : i = 1
  · subst i
    rw [zeroJetEval_resolventCoefficient j (by omega)]
    simp
  · by_cases hj : j = 1
    · subst j
      rw [zeroJetEval_resolventCoefficient i (by omega)]
      simp [hi]
    · simp [hi, hj]

@[simp] theorem zeroJetEval_translation_dx (p : Jet) :
    zeroJetEval (evolution 1 (dx p)) = 0 := by
  rw [← dx_evolution_commute, zeroJetEval_dx]

theorem zeroJetEval_translation_concomitant (p q : Jet) :
    zeroJetEval (evolution 1 (lenardConcomitant4 p q)) =
      8*zeroJetEval p*zeroJetEval q := by
  have h8 : evolution 1 (8 : Jet) = 0 := (evolution 1).map_natCast 8
  simp only [lenardConcomitant4, Function.iterate_succ_apply',
    Function.iterate_zero_apply, map_add, map_sub, Derivation.leibniz,
    smul_eq_mul, map_mul, zeroJetEval_translation_dx, zeroJetEval_dx,
    evolution_X, Function.iterate_zero_apply, h8, zero_mul, mul_zero,
    add_zero, sub_zero]
  simp only [zeroJetEval, eval_X, map_one, map_ofNat, mul_zero, zero_mul, zero_add]
  ring

theorem zeroJetEval_translation_nat_mul (a : ℕ) (p : Jet) :
    zeroJetEval (evolution 1 ((a : Jet)*p)) =
      (a : ℚ)*zeroJetEval (evolution 1 p) := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul, Derivation.map_natCast, mul_zero, add_zero, map_mul, map_natCast]

private theorem zeroJetEval_translation_four_mul (p : Jet) :
    zeroJetEval (evolution 1 (4*p)) = 4*zeroJetEval (evolution 1 p) := by
  simpa only [Nat.cast_ofNat] using zeroJetEval_translation_nat_mul 4 p

private theorem zeroJetEval_translation_two_mul (p : Jet) :
    zeroJetEval (evolution 1 (2*p)) = 2*zeroJetEval (evolution 1 p) := by
  simpa only [Nat.cast_ofNat] using zeroJetEval_translation_nat_mul 2 p

theorem zeroJetEval_translation_primitiveProduct4 (N i : ℕ) (hN : 2 ≤ N) :
    zeroJetEval (evolution 1 (primitiveProduct4 N i)) = 0 := by
  induction i with
  | zero =>
    rw [primitiveProduct4, zeroJetEval_translation_four_mul,
      zeroJetEval_translation_resolvent, ite_eq_right (show N ≠ 1 by omega), mul_zero]
  | succ i ih =>
    rw [primitiveProduct4, map_sub, map_add, map_sub, map_add, ih,
      zeroJetEval_translation_concomitant, mul_assoc (4 : Jet),
      zeroJetEval_translation_four_mul,
      zeroJetEval_translation_product (i+1) (N-(i+1)) (by omega), mul_zero, zero_add]
    have hc : zeroJetEval (resolventCoefficient i) *
        zeroJetEval (resolventCoefficient (N-(i+1))) = 0 := by
      by_cases hi : i = 0
      · subst i
        rw [zeroJetEval_resolventCoefficient (N-(0+1)) (by omega), mul_zero]
      · rw [zeroJetEval_resolventCoefficient i (by omega), zero_mul]
    rw [mul_assoc, hc]
    simp

theorem zeroJetEval_translation_tauOmega4 (m n : ℕ) (hmn : 1 ≤ m+n) :
    zeroJetEval (evolution 1 (tauOmega4 m n)) = 0 := by
  rw [tauOmega4, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [map_sub, map_sub, mul_assoc (4 : Jet),
    zeroJetEval_translation_two_mul, zeroJetEval_translation_four_mul,
    zeroJetEval_translation_primitiveProduct4 (m+n+1) i (by omega),
    zeroJetEval_translation_product i (m+n+1-i) (by omega)]
  ring

theorem zeroJetEval_translation_tauOmega (m n : ℕ) (hmn : 1 ≤ m+n) :
    zeroJetEval (evolution 1 (tauOmega m n)) = 0 := by
  rw [tauOmega, evolution_apply_C_mul, map_mul,
    zeroJetEval_translation_tauOmega4 m n hmn, mul_zero]

end WP.Analysis.DifferentialPolynomials
