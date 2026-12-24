import Papers.WP.Proof.Intersection.ZeroJet

noncomputable section
open MvPolynomial
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

/-- Four times the bilinear concomitant of the Lenard differential operator. -/
def lenardConcomitant4 (p q : Jet) : Jet :=
  8*X 0*p*q + p*((dx : Jet → Jet)^[2] q) - dx p*dx q +
    ((dx : Jet → Jet)^[2] p)*q

private theorem dx_four : dx (4 : Jet) = 0 := dx.map_natCast 4
private theorem dx_eight : dx (8 : Jet) = 0 := dx.map_natCast 8
private theorem dx_two : dx (2 : Jet) = 0 := dx.map_natCast 2

theorem dx_lenardConcomitant4 (i j : ℕ) :
    dx (lenardConcomitant4 (resolventCoefficient i) (resolventCoefficient j)) =
      4*resolventCoefficient i*dx (resolventCoefficient (j+1)) +
      4*resolventCoefficient j*dx (resolventCoefficient (i+1)) := by
  have hi := resolventCoefficient_lenard i
  have hj := resolventCoefficient_lenard j
  simp only [lenardConcomitant4, map_add, map_sub, Derivation.leibniz,
    Function.iterate_succ_apply', Function.iterate_zero_apply, dx_X, dx_eight,
    smul_eq_mul, mul_zero, add_zero] at *
  linear_combination -resolventCoefficient i*hj-resolventCoefficient j*hi

/-- Explicit antiderivatives for all products `S_i D S_(N-i)`. -/
def primitiveProduct4 (N : ℕ) : ℕ → Jet
  | 0 => 4*resolventCoefficient N
  | i+1 => primitiveProduct4 N i +
      4*resolventCoefficient (i+1)*resolventCoefficient (N-(i+1)) -
      lenardConcomitant4 (resolventCoefficient i) (resolventCoefficient (N-(i+1)))

theorem dx_primitiveProduct4 (N i : ℕ) (hi : i ≤ N) :
    dx (primitiveProduct4 N i) =
      4*resolventCoefficient i*dx (resolventCoefficient (N-i)) := by
  induction i with
  | zero => simp [primitiveProduct4, Derivation.leibniz, smul_eq_mul, dx_four]
  | succ i ih =>
    rw [primitiveProduct4, map_sub, map_add, ih (by omega), dx_lenardConcomitant4]
    have hN : N-i = N-(i+1)+1 := by omega
    simp only [Derivation.leibniz, smul_eq_mul, dx_four, mul_zero, add_zero]
    rw [hN]
    ring

/-- A constructed, unnormalized tau Hessian polynomial; no antiderivative is assumed. -/
def tauOmega4 (m n : ℕ) : Jet :=
  ∑ i ∈ Finset.range (n+1),
    (2*primitiveProduct4 (m+n+1) i -
      4*resolventCoefficient i*resolventCoefficient (m+n+1-i))

theorem dx_tauOmega4 (m n : ℕ) :
    dx (tauOmega4 m n) =
      4*evolution (dx (resolventCoefficient (m+1))) (resolventCoefficient (n+1)) := by
  rw [tauOmega4, map_sum, resolventCoefficient_evolution, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [map_sub]
  simp only [Derivation.leibniz, smul_eq_mul, dx_two, dx_four, mul_zero, add_zero]
  rw [dx_primitiveProduct4 _ _ (by omega)]
  have he : m+1+(n-i) = m+n+1-i := by omega
  rw [he]
  ring

@[simp] theorem zeroJetEval_lenardConcomitant4 (p q : Jet) :
    zeroJetEval (lenardConcomitant4 p q) = 0 := by
  simp only [lenardConcomitant4, map_add, map_sub, map_mul,
    Function.iterate_succ_apply', Function.iterate_zero_apply, zeroJetEval_dx,
    mul_zero, zero_mul, add_zero, sub_zero]
  simp [zeroJetEval]

theorem zeroJetEval_primitiveProduct4 (N i : ℕ) (hN : 0 < N) :
    zeroJetEval (primitiveProduct4 N i) = 0 := by
  induction i with
  | zero => rw [primitiveProduct4, map_mul, zeroJetEval_resolventCoefficient N hN, mul_zero]
  | succ i ih =>
    rw [primitiveProduct4, map_sub, map_add, map_mul, ih,
      zeroJetEval_lenardConcomitant4, map_mul,
      zeroJetEval_resolventCoefficient (i+1) (by omega)]
    simp

@[simp] theorem zeroJetEval_tauOmega4 (m n : ℕ) : zeroJetEval (tauOmega4 m n) = 0 := by
  rw [tauOmega4, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [map_sub, map_mul, zeroJetEval_primitiveProduct4 _ _ (by omega), mul_zero,
    map_mul, map_mul]
  by_cases hi0 : i = 0
  · subst i
    rw [Nat.sub_zero, zeroJetEval_resolventCoefficient (m+n+1) (by omega)]
    simp
  · rw [zeroJetEval_resolventCoefficient i (by omega)]
    simp

end WP.Analysis.DifferentialPolynomials
