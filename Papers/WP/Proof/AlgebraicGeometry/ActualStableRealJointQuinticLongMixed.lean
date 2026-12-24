import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticMixedSides

/-! The genus-two side of the separating cut on the 5-point lists. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal

variable (P : PsiTheory)

set_option maxHeartbeats 3000000 in
-- Enumerate all subsets of the labelled marks in powerset order.
private theorem points (a b c d e : ℤ) :
    edgeSum P 2 [a, b, c, d, e] =
      (((((edge P 2 [] [a, b, c, d, e] +
      edge P 2 [e] [a, b, c, d]) +
      (edge P 2 [d] [a, b, c, e] +
      edge P 2 [d, e] [a, b, c])) +
      ((edge P 2 [c] [a, b, d, e] +
      edge P 2 [c, e] [a, b, d]) +
      (edge P 2 [c, d] [a, b, e] +
      edge P 2 [c, d, e] [a, b]))) +
      (((edge P 2 [b] [a, c, d, e] +
      edge P 2 [b, e] [a, c, d]) +
      (edge P 2 [b, d] [a, c, e] +
      edge P 2 [b, d, e] [a, c])) +
      ((edge P 2 [b, c] [a, d, e] +
      edge P 2 [b, c, e] [a, d]) +
      (edge P 2 [b, c, d] [a, e] +
      edge P 2 [b, c, d, e] [a])))) +
      ((((edge P 2 [a] [b, c, d, e] +
      edge P 2 [a, e] [b, c, d]) +
      (edge P 2 [a, d] [b, c, e] +
      edge P 2 [a, d, e] [b, c])) +
      ((edge P 2 [a, c] [b, d, e] +
      edge P 2 [a, c, e] [b, d]) +
      (edge P 2 [a, c, d] [b, e] +
      edge P 2 [a, c, d, e] [b]))) +
      (((edge P 2 [a, b] [c, d, e] +
      edge P 2 [a, b, e] [c, d]) +
      (edge P 2 [a, b, d] [c, e] +
      edge P 2 [a, b, d, e] [c])) +
      ((edge P 2 [a, b, c] [d, e] +
      edge P 2 [a, b, c, e] [d]) +
      (edge P 2 [a, b, c, d] [e] +
      edge P 2 [a, b, c, d, e] []))))) := by
  simp [edgeSum,show Finset.range 5 = {0, 1, 2, 3, 4} by decide,Finset.sum_powerset_insert,
    List.filter,show ({4} : Finset ℕ).powerset = {∅,{4}} by decide,
    selected,show List.range 5 = [0, 1, 2, 3, 4] by decide]

set_option maxHeartbeats 6000000 in
-- Evaluate all labelled cuts with a genus-two component.
theorem long_mixed :
    edgeSum P 2 [7, 5, 2, 2, 2] = -defect P 3 [4,4] / 90 ∧
    edgeSum P 2 [6, 5, 3, 2, 2] = -2029 * defect P 3 [4,4] / 17280 ∧
    edgeSum P 2 [6, 4, 3, 3, 2] = -131 * defect P 3 [4,4] / 1440 ∧
    edgeSum P 2 [5, 4, 4, 3, 2] = 623 * defect P 3 [4,4] / 1440 ∧
    edgeSum P 2 [5, 4, 3, 3, 3] = -17 * defect P 3 [4,4] / 80 ∧
    edgeSum P 2 [6, 3, 3, 3, 3] = -7 * defect P 3 [4,4] / 144 ∧
    edgeSum P 2 [6, 4, 4, 2, 2] = 31 * defect P 3 [4,4] / 144 ∧
    edgeSum P 2 [7, 4, 3, 2, 2] = -157 * defect P 3 [4,4] / 2880 ∧
    edgeSum P 2 [7, 3, 3, 3, 2] = -109 * defect P 3 [4,4] / 576 ∧
    edgeSum P 2 [8, 3, 3, 2, 2] = 0 ∧
    edgeSum P 2 [8, 4, 2, 2, 2] = 0 ∧
    edgeSum P 2 [9, 3, 2, 2, 2] = 0 := by
  obtain ⟨a,b,c,d,e⟩ := quadratic_double P
  obtain ⟨j0,j1,j2,j3,j4,j5,j6,j7,j8,j9,j10,j11,j12⟩ := cubic_double P
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    rw [points]
    norm_num [edge,a,b,c,d,e,j0,j1,j2,j3,j4,j5,j6,j7,j8,j9,j10,j11,j12] <;> ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
