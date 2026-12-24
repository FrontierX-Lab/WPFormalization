import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVProduct

/-! The four bilinear terms of the weighted Hessian equation on the actual background. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.Analysis.DifferentialPolynomials MvPolynomial

theorem timeValue_hessian (P : PsiTheory) (m n : ℕ) {g M : ℕ}
    (h : m + n + M + 1 = 3 * g) :
    timeValue M (weightedTauHessian m n) = normalized P g [m,n] 0 := by
  simpa using timeValue_desc P (desc_hessian m n) (by simp) (g := g) (M := M)
    (by simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]; omega)

theorem timeValue_CC (P : PsiTheory) (n m : ℕ) {g M : ℕ}
    (h : n + m + M + 3 = 3 * g) :
    timeValue M (timeC n * timeC m) = ∑ j ∈ Finset.range (g - 1 + 1),
      normalized P j [n,0,0] 0 * normalized P (g - 1 - j) [m,0,0] 0 := by
  simpa using timeValue_mul P (desc_timeC n) (desc_timeC m) (by simp) (by simp)
    (g := g - 1) (M := M)
    (by simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]; omega)

theorem timeValue_BB (P : PsiTheory) (n m : ℕ) {g M : ℕ}
    (h : n + m + M + 3 = 3 * g) :
    timeValue M (timeB (n + 1) * timeB m) = ∑ j ∈ Finset.range (g + 1),
      normalized P j [n + 1,0] 0 * normalized P (g - j) [m,0] 0 := by
  simpa using timeValue_mul P (desc_timeB (n + 1)) (desc_timeB m) (by simp; omega) (by simp)
    (g := g) (M := M)
    (by simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]; omega)

theorem timeValue_HB (P : PsiTheory) (n m : ℕ) {g M : ℕ}
    (h : n + m + M + 3 = 3 * g) :
    timeValue M (weightedTauHessian n 1 * timeB m) = ∑ j ∈ Finset.range (g + 1),
      normalized P j [n,1] 0 * normalized P (g - j) [m,0] 0 := by
  simpa using timeValue_mul P (desc_hessian n 1) (desc_timeB m) (by simp) (by simp)
    (g := g) (M := M)
    (by simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]; omega)

theorem timeValue_DB (P : PsiTheory) (n m : ℕ) {g M : ℕ}
    (h : n + m + M + 3 = 3 * g) :
    timeValue M (spatialDerivative (timeC n) * timeB m) = ∑ j ∈ Finset.range (g - 1 + 1),
      normalized P j [n,0,0,0] 0 * normalized P (g - 1 - j) [m,0] 0 := by
  simpa using timeValue_mul P (desc_timeC_space n) (desc_timeB m) (by simp) (by simp)
    (g := g - 1) (M := M)
    (by simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]; omega)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
