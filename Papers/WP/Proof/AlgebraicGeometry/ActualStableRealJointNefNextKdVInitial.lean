import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVActual

/-! Specialization of the first KdV row with an arbitrary second marking. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.Analysis.DifferentialPolynomials MvPolynomial

def jetProduct (P : PsiTheory) (g n : ℕ) :=
  ∑ j ∈ Finset.range (g + 1), rawJetB P j 0 * rawJetB P (g - j) n

theorem jetProduct_excess (P : PsiTheory) (g n : ℕ) (h : 3 * g < n + 2) :
    jetProduct P g n = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have := Finset.mem_range.mp hj
  by_cases hi : j = 0
  · rw [rawJetB_excess P j 0 (by omega), zero_mul]
  rw [rawJetB_excess P (g - j) n (by omega), mul_zero]

theorem weighted_two_point_initial (P : PsiTheory) (g n : ℕ) :
    4 * normalized P g [n,1] 0 = 12 * rawJetB P g (n + 1) - 12 * jetProduct P g n -
      (if g = 0 then 0 else 2 * normalized P (g - 1) [n,0,0,0] 0) := by
  by_cases ht : 3 * g < n + 2
  · rw [normalized_excess P g [n,1] 0 (by simp [dimension]; omega),
      rawJetB_excess P g (n + 1) ht, jetProduct_excess P g n ht]
    split
    · ring
    rw [normalized_excess P (g - 1) [n,0,0,0] 0 (by simp [dimension]; omega)]
    ring
  let M := 3 * g - (n + 2)
  have he : n + M + 2 = 3 * g := by unfold M; omega
  have he₁ : timeValue M (weightedTauHessian 0 0 * weightedTauHessian n 0) =
      jetProduct P g n := by
    simpa [jetProduct, rawJetB, timeB] using timeValue_mul P (desc_timeB 0) (desc_timeB n)
      (by simp) (by simp) (g := g) (M := M)
      (by simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]; omega)
  have he₂ : timeValue M (spatialDerivative (spatialDerivative (weightedTauHessian n 0))) =
      normalized P (g - 1) [n,0,0,0] 0 := by
    simpa [timeC, timeB] using timeValue_desc P (desc_timeC_space n) (by simp) (g := g - 1) (M := M)
      (by simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]; omega)
  have h := congrArg (timeValue M) (jet_weighted_initial n)
  rw [mul_assoc] at h
  simp only [timeValue_num, timeValue_sub, he₁, he₂,
    timeValue_hessian P n 1 (g := g) (M := M) (by omega),
    timeValue_hessian P (n + 1) 0 (g := g) (M := M) (by omega)] at h
  rw [ite_eq_right (by omega : g ≠ 0)]
  exact h

theorem rawJetD_reduced (P : PsiTheory) (g n : ℕ) :
    rawJetD P g n =
      24 * rawJetB P g (n + 1) - 12 * normalized P g [n,1] 0 - 12 * jetProduct P g n := by
  unfold rawJetD
  linear_combination weighted_two_point_initial P g n

theorem rawJetD_positive_terms (P : PsiTheory) (g n : ℕ) :
    rawJetD P g n =
      24 * jetProduct P g n - 12 * rawJetB P g (n + 1) +
        3 * (if g = 0 then 0 else 2 * normalized P (g - 1) [n,0,0,0] 0) := by
  unfold rawJetD
  linear_combination -2 * weighted_two_point_initial P g n

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
