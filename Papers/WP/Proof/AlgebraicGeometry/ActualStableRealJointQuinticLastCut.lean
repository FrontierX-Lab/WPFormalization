import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticWideCut

/-! Separating terms on the five- and six-point boundary. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal

variable (P : PsiTheory)

set_option maxHeartbeats 6000000 in
-- Enumerate the subsets in their powerset recursion order.
private theorem five_points (a b c d e : ℤ) :
    edgeSum P 1 [a,b,c,d,e] =
      (((((edge P 1 [] [a,b,c,d,e] +
      edge P 1 [e] [a,b,c,d]) +
      (edge P 1 [d] [a,b,c,e] +
      edge P 1 [d,e] [a,b,c])) +
      ((edge P 1 [c] [a,b,d,e] +
      edge P 1 [c,e] [a,b,d]) +
      (edge P 1 [c,d] [a,b,e] +
      edge P 1 [c,d,e] [a,b]))) +
      (((edge P 1 [b] [a,c,d,e] +
      edge P 1 [b,e] [a,c,d]) +
      (edge P 1 [b,d] [a,c,e] +
      edge P 1 [b,d,e] [a,c])) +
      ((edge P 1 [b,c] [a,d,e] +
      edge P 1 [b,c,e] [a,d]) +
      (edge P 1 [b,c,d] [a,e] +
      edge P 1 [b,c,d,e] [a])))) +
      ((((edge P 1 [a] [b,c,d,e] +
      edge P 1 [a,e] [b,c,d]) +
      (edge P 1 [a,d] [b,c,e] +
      edge P 1 [a,d,e] [b,c])) +
      ((edge P 1 [a,c] [b,d,e] +
      edge P 1 [a,c,e] [b,d]) +
      (edge P 1 [a,c,d] [b,e] +
      edge P 1 [a,c,d,e] [b]))) +
      (((edge P 1 [a,b] [c,d,e] +
      edge P 1 [a,b,e] [c,d]) +
      (edge P 1 [a,b,d] [c,e] +
      edge P 1 [a,b,d,e] [c])) +
      ((edge P 1 [a,b,c] [d,e] +
      edge P 1 [a,b,c,e] [d]) +
      (edge P 1 [a,b,c,d] [e] +
      edge P 1 [a,b,c,d,e] []))))) := by
  simp [edgeSum,show Finset.range 5 = {0, 1, 2, 3, 4} by decide,Finset.sum_powerset_insert,
    List.filter,show ({4} : Finset ℕ).powerset = {∅,{4}} by decide,
    selected,show List.range 5 = [0, 1, 2, 3, 4] by decide]

set_option maxHeartbeats 6000000 in
-- Enumerate the subsets in their powerset recursion order.
private theorem six_points (a b c d e f : ℤ) :
    edgeSum P 1 [a,b,c,d,e,f] =
      ((((((edge P 1 [] [a,b,c,d,e,f] +
      edge P 1 [f] [a,b,c,d,e]) +
      (edge P 1 [e] [a,b,c,d,f] +
      edge P 1 [e,f] [a,b,c,d])) +
      ((edge P 1 [d] [a,b,c,e,f] +
      edge P 1 [d,f] [a,b,c,e]) +
      (edge P 1 [d,e] [a,b,c,f] +
      edge P 1 [d,e,f] [a,b,c]))) +
      (((edge P 1 [c] [a,b,d,e,f] +
      edge P 1 [c,f] [a,b,d,e]) +
      (edge P 1 [c,e] [a,b,d,f] +
      edge P 1 [c,e,f] [a,b,d])) +
      ((edge P 1 [c,d] [a,b,e,f] +
      edge P 1 [c,d,f] [a,b,e]) +
      (edge P 1 [c,d,e] [a,b,f] +
      edge P 1 [c,d,e,f] [a,b])))) +
      ((((edge P 1 [b] [a,c,d,e,f] +
      edge P 1 [b,f] [a,c,d,e]) +
      (edge P 1 [b,e] [a,c,d,f] +
      edge P 1 [b,e,f] [a,c,d])) +
      ((edge P 1 [b,d] [a,c,e,f] +
      edge P 1 [b,d,f] [a,c,e]) +
      (edge P 1 [b,d,e] [a,c,f] +
      edge P 1 [b,d,e,f] [a,c]))) +
      (((edge P 1 [b,c] [a,d,e,f] +
      edge P 1 [b,c,f] [a,d,e]) +
      (edge P 1 [b,c,e] [a,d,f] +
      edge P 1 [b,c,e,f] [a,d])) +
      ((edge P 1 [b,c,d] [a,e,f] +
      edge P 1 [b,c,d,f] [a,e]) +
      (edge P 1 [b,c,d,e] [a,f] +
      edge P 1 [b,c,d,e,f] [a]))))) +
      (((((edge P 1 [a] [b,c,d,e,f] +
      edge P 1 [a,f] [b,c,d,e]) +
      (edge P 1 [a,e] [b,c,d,f] +
      edge P 1 [a,e,f] [b,c,d])) +
      ((edge P 1 [a,d] [b,c,e,f] +
      edge P 1 [a,d,f] [b,c,e]) +
      (edge P 1 [a,d,e] [b,c,f] +
      edge P 1 [a,d,e,f] [b,c]))) +
      (((edge P 1 [a,c] [b,d,e,f] +
      edge P 1 [a,c,f] [b,d,e]) +
      (edge P 1 [a,c,e] [b,d,f] +
      edge P 1 [a,c,e,f] [b,d])) +
      ((edge P 1 [a,c,d] [b,e,f] +
      edge P 1 [a,c,d,f] [b,e]) +
      (edge P 1 [a,c,d,e] [b,f] +
      edge P 1 [a,c,d,e,f] [b])))) +
      ((((edge P 1 [a,b] [c,d,e,f] +
      edge P 1 [a,b,f] [c,d,e]) +
      (edge P 1 [a,b,e] [c,d,f] +
      edge P 1 [a,b,e,f] [c,d])) +
      ((edge P 1 [a,b,d] [c,e,f] +
      edge P 1 [a,b,d,f] [c,e]) +
      (edge P 1 [a,b,d,e] [c,f] +
      edge P 1 [a,b,d,e,f] [c]))) +
      (((edge P 1 [a,b,c] [d,e,f] +
      edge P 1 [a,b,c,f] [d,e]) +
      (edge P 1 [a,b,c,e] [d,f] +
      edge P 1 [a,b,c,e,f] [d])) +
      ((edge P 1 [a,b,c,d] [e,f] +
      edge P 1 [a,b,c,d,f] [e]) +
      (edge P 1 [a,b,c,d,e] [f] +
      edge P 1 [a,b,c,d,e,f] [])))))) := by
  simp [edgeSum,show Finset.range 6 = {0, 1, 2, 3, 4, 5} by decide,Finset.sum_powerset_insert,
    List.filter,show ({5} : Finset ℕ).powerset = {∅,{5}} by decide,
    selected,show List.range 6 = [0, 1, 2, 3, 4, 5] by decide]

set_option maxHeartbeats 8000000 in
-- Specialize the subset expansion at all labelled branch configurations.
theorem long_first :
    edgeSum P 1 [7, 5, 2, 2, 2] = defect P 4 [0, 0, 7, 5, 2] / 6 +
      defect P 4 [0, 0, 7, 5, 2] / 6 +
      defect P 4 [0, 0, 7, 5, 2] / 6 ∧
    edgeSum P 1 [6, 5, 3, 2, 2] = defect P 4 [0, 0, 6, 5, 2, 2] / 24 +
      defect P 4 [0, 0, 6, 5, 3] / 6 ∧
    edgeSum P 1 [6, 4, 3, 3, 2] = defect P 4 [0, 0, 6, 4, 3, 2] / 24 +
      defect P 4 [0, 0, 6, 4, 3, 2] / 24 ∧
    edgeSum P 1 [5, 4, 4, 3, 2] = defect P 4 [0, 0, 5, 4, 4, 2] / 24 ∧
    edgeSum P 1 [5, 4, 3, 3, 3] = defect P 4 [0, 0, 5, 4, 3, 3] / 24 +
      defect P 4 [0, 0, 5, 4, 3, 3] / 24 +
      defect P 4 [0, 0, 5, 4, 3, 3] / 24 ∧
    edgeSum P 1 [6, 3, 3, 3, 3] = defect P 4 [0, 0, 6, 3, 3, 3] / 24 +
      defect P 4 [0, 0, 6, 3, 3, 3] / 24 +
      defect P 4 [0, 0, 6, 3, 3, 3] / 24 +
      defect P 4 [0, 0, 6, 3, 3, 3] / 24 ∧
    edgeSum P 1 [6, 4, 4, 2, 2] = defect P 4 [0, 0, 6, 4, 4] / 6 ∧
    edgeSum P 1 [7, 4, 3, 2, 2] = defect P 4 [0, 0, 7, 4, 2, 2] / 24 +
      defect P 4 [0, 0, 7, 4, 3] / 6 ∧
    edgeSum P 1 [7, 3, 3, 3, 2] = defect P 4 [0, 0, 7, 3, 3, 2] / 24 +
      defect P 4 [0, 0, 7, 3, 3, 2] / 24 +
      defect P 4 [0, 0, 7, 3, 3, 2] / 24 ∧
    edgeSum P 1 [8, 3, 3, 2, 2] = defect P 4 [0, 0,8, 3, 2, 2] / 24 +
      defect P 4 [0, 0,8, 3, 2, 2] / 24 +
      defect P 4 [0, 0,8, 3, 3] / 6 ∧
    edgeSum P 1 [8,4,2,2,2] = 3 * (defect P 4 [0,0,8,4,2] / 6) ∧
    edgeSum P 1 [9,3,2,2,2] = defect P 4 [0,0,9,2,2,2] / 24 +
      3 * (defect P 4 [0,0,9,3,2] / 6) ∧
    edgeSum P 1 [4, 3, 3, 3, 3, 3] = defect P 4 [0, 0, 4, 3, 3, 3, 3] / 24 +
      defect P 4 [0, 0, 4, 3, 3, 3, 3] / 24 +
      defect P 4 [0, 0, 4, 3, 3, 3, 3] / 24 +
      defect P 4 [0, 0, 4, 3, 3, 3, 3] / 24 +
      defect P 4 [0, 0, 4, 3, 3, 3, 3] / 24 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    first | rw [five_points] | rw [six_points]
    norm_num [edge,single_value,pair_value]
    ring

theorem last_cut (h : Quartic.FromFive) :
    separating P [7, 5, 2, 2, 2] = defect P 4 [0, 0, 7, 5, 2] / 6 +
      defect P 4 [0, 0, 7, 5, 2] / 6 +
      defect P 4 [0, 0, 7, 5, 2] / 6 ∧
    separating P [6, 5, 3, 2, 2] = defect P 4 [0, 0, 6, 5, 2, 2] / 24 +
      defect P 4 [0, 0, 6, 5, 3] / 6 ∧
    separating P [6, 4, 3, 3, 2] = defect P 4 [0, 0, 6, 4, 3, 2] / 24 +
      defect P 4 [0, 0, 6, 4, 3, 2] / 24 ∧
    separating P [5, 4, 4, 3, 2] = defect P 4 [0, 0, 5, 4, 4, 2] / 24 ∧
    separating P [5, 4, 3, 3, 3] = defect P 4 [0, 0, 5, 4, 3, 3] / 24 +
      defect P 4 [0, 0, 5, 4, 3, 3] / 24 +
      defect P 4 [0, 0, 5, 4, 3, 3] / 24 ∧
    separating P [6, 3, 3, 3, 3] = defect P 4 [0, 0, 6, 3, 3, 3] / 24 +
      defect P 4 [0, 0, 6, 3, 3, 3] / 24 +
      defect P 4 [0, 0, 6, 3, 3, 3] / 24 +
      defect P 4 [0, 0, 6, 3, 3, 3] / 24 ∧
    separating P [6, 4, 4, 2, 2] = defect P 4 [0, 0, 6, 4, 4] / 6 ∧
    separating P [7, 4, 3, 2, 2] = defect P 4 [0, 0, 7, 4, 2, 2] / 24 +
      defect P 4 [0, 0, 7, 4, 3] / 6 ∧
    separating P [7, 3, 3, 3, 2] = defect P 4 [0, 0, 7, 3, 3, 2] / 24 +
      defect P 4 [0, 0, 7, 3, 3, 2] / 24 +
      defect P 4 [0, 0, 7, 3, 3, 2] / 24 ∧
    separating P [8, 3, 3, 2, 2] = defect P 4 [0, 0,8, 3, 2, 2] / 24 +
      defect P 4 [0, 0,8, 3, 2, 2] / 24 +
      defect P 4 [0, 0,8, 3, 3] / 6 ∧
    separating P [4, 3, 3, 3, 3, 3] = defect P 4 [0, 0, 4, 3, 3, 3, 3] / 24 +
      defect P 4 [0, 0, 4, 3, 3, 3, 3] / 24 +
      defect P 4 [0, 0, 4, 3, 3, 3, 3] / 24 +
      defect P 4 [0, 0, 4, 3, 3, 3, 3] / 24 +
      defect P 4 [0, 0, 4, 3, 3, 3, 3] / 24 := by
  obtain ⟨a,b,c,d,e,f,g,i,j,k,_,_,l⟩ := long_first P
  simp only [edge_sum P h]
  exact ⟨a,b,c,d,e,f,g,i,j,k,l⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
