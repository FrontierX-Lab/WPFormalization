import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVSupport

/-! Second differences of the original normalized two-point amplitudes. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.Analysis.DifferentialPolynomials MvPolynomial

theorem weighted_two_point_second (P : PsiTheory) {g : ℕ} (hg : 1 ≤ g) (n m : ℕ) :
    12 * (normalized P g [m,n + 2] 0 - 2 * normalized P g [m + 1,n + 1] 0 +
      normalized P g [m + 2,n] 0) =
      6 * jetTermC P (g - 1) n m - jetTerm P g n m - jetTerm P g m n := by
  by_cases ht : 3 * g < n + m + 3
  · rw [normalized_excess P g [m,n + 2] 0 (by simp [dimension]; omega),
      normalized_excess P g [m + 1,n + 1] 0 (by simp [dimension]; omega),
      normalized_excess P g [m + 2,n] 0 (by simp [dimension]; omega),
      jetTermC_excess P (g - 1) n m (by omega), jetTerm_excess P g n m ht,
      jetTerm_excess P g m n (by omega)]
    ring
  let M := 3 * g - (n + m + 3)
  have he : n + m + M + 3 = 3 * g := by unfold M; omega
  have h := congrArg (timeValue M) (time_hessian_second m n)
  rw [mul_comm (timeB n) (timeD12 m)] at h
  simp only [timeValue_num, timeValue_add, timeValue_sub, timeValue_term P n m he,
    timeValue_term P m n (g := g) (M := M) (by omega), timeValue_CC P n m he,
    timeValue_hessian P m (n + 2) (g := g) (M := M) (by omega),
    timeValue_hessian P (m + 1) (n + 1) (g := g) (M := M) (by omega),
    timeValue_hessian P (m + 2) n (g := g) (M := M) (by omega)] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
