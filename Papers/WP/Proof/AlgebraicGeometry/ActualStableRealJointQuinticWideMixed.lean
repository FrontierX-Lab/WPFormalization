import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticMixedSides

/-! The genus-two side of the separating cut on the 4-point lists. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal

variable (P : PsiTheory)

set_option maxHeartbeats 3000000 in
-- Enumerate all subsets of the labelled marks in powerset order.
private theorem points (a b c d : ℤ) :
    edgeSum P 2 [a, b, c, d] =
      ((((edge P 2 [] [a, b, c, d] +
      edge P 2 [d] [a, b, c]) +
      (edge P 2 [c] [a, b, d] +
      edge P 2 [c, d] [a, b])) +
      ((edge P 2 [b] [a, c, d] +
      edge P 2 [b, d] [a, c]) +
      (edge P 2 [b, c] [a, d] +
      edge P 2 [b, c, d] [a]))) +
      (((edge P 2 [a] [b, c, d] +
      edge P 2 [a, d] [b, c]) +
      (edge P 2 [a, c] [b, d] +
      edge P 2 [a, c, d] [b])) +
      ((edge P 2 [a, b] [c, d] +
      edge P 2 [a, b, d] [c]) +
      (edge P 2 [a, b, c] [d] +
      edge P 2 [a, b, c, d] [])))) := by
  simp [edgeSum,show Finset.range 4 = {0, 1, 2, 3} by decide,Finset.sum_powerset_insert,
    List.filter,show ({3} : Finset ℕ).powerset = {∅,{3}} by decide,
    selected,show List.range 4 = [0, 1, 2, 3] by decide]

set_option maxHeartbeats 6000000 in
-- Evaluate all labelled cuts with a genus-two component.
theorem wide_mixed :
    edgeSum P 2 [10, 3, 2, 2] = 0 ∧
    edgeSum P 2 [9, 4, 2, 2] = 0 ∧
    edgeSum P 2 [9, 3, 3, 2] = 0 ∧
    edgeSum P 2 [8, 5, 2, 2] = 0 ∧
    edgeSum P 2 [8, 4, 3, 2] = 0 ∧
    edgeSum P 2 [8, 3, 3, 3] = 0 ∧
    edgeSum P 2 [7, 6, 2, 2] = -defect P 3 [4,4] / 3456 ∧
    edgeSum P 2 [7, 5, 3, 2] = -defect P 3 [4,4] / 270 ∧
    edgeSum P 2 [7, 4, 4, 2] = 0 ∧
    edgeSum P 2 [7, 4, 3, 3] = -17 * defect P 3 [4,4] / 1440 ∧
    edgeSum P 2 [6, 5, 4, 2] = 73 * defect P 3 [4,4] / 5760 ∧
    edgeSum P 2 [6, 5, 3, 3] = -defect P 3 [4,4] / 288 ∧
    edgeSum P 2 [6, 4, 4, 3] = 49 * defect P 3 [4,4] / 2880 ∧
    edgeSum P 2 [5, 4, 4, 4] = 0 := by
  obtain ⟨a,b,c,d,e⟩ := quadratic_double P
  obtain ⟨j0,j1,j2,j3,j4,j5,j6,j7,j8,j9,j10,j11,j12⟩ := cubic_double P
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    rw [points]
    norm_num [edge,a,b,c,d,e,j0,j1,j2,j3,j4,j5,j6,j7,j8,j9,j10,j11,j12] <;> ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
