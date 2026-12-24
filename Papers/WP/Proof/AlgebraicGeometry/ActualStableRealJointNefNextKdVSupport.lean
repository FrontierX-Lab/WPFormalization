import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVTerm

/-! Dimension support for the differentiated KdV terms. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.Analysis.DifferentialPolynomials MvPolynomial

def jetTermC (P : PsiTheory) (g n m : ℕ) :=
  ∑ j ∈ Finset.range (g + 1), rawJetC P j n * rawJetC P (g - j) m

theorem rawJetB_excess (P : PsiTheory) (g n : ℕ) (h : 3 * g < n + 1) :
    rawJetB P g n = 0 := by
  unfold rawJetB
  by_cases hg : g = 0
  · subst g
    exact normalized_unstable P 0 _ 0 (by simp [Stable])
  exact normalized_excess P _ _ 0 (by simp [dimension]; omega)

theorem rawJetC_excess (P : PsiTheory) (g n : ℕ) (h : 3 * g < n) :
    rawJetC P g n = 0 := by
  exact normalized_excess P _ [n,0,0] 0 (by simp [dimension]; omega)

theorem rawJetD_excess (P : PsiTheory) (g n : ℕ) (h : 3 * g < n + 2) :
    rawJetD P g n = 0 := by
  rw [rawJetD, rawJetB_excess P g (n + 1) h,
    normalized_excess P g [n,1] 0 (by simp [dimension]; omega)]
  split
  · ring
  rw [normalized_excess P (g - 1) [n,0,0,0] 0 (by simp [dimension]; omega)]
  ring

theorem jetTerm_excess (P : PsiTheory) (g n m : ℕ) (h : 3 * g < n + m + 3) :
    jetTerm P g n m = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have := Finset.mem_range.mp hj
  by_cases hi : 3 * j < n + 2
  · rw [rawJetD_excess P j n hi, zero_mul]
  rw [rawJetB_excess P (g - j) m (by omega), mul_zero]

theorem jetTermC_excess (P : PsiTheory) (g n m : ℕ) (h : 3 * g < n + m) :
    jetTermC P g n m = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have := Finset.mem_range.mp hj
  by_cases hi : 3 * j < n
  · rw [rawJetC_excess P j n hi, zero_mul]
  rw [rawJetC_excess P (g - j) m (by omega), mul_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
