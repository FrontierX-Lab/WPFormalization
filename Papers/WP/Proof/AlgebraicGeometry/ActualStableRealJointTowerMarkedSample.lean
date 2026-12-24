import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedTwelve
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedRead

/-! Expansion of the same characteristic for all four one-point readings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.FifthAxis

open Universal WP.Analysis.DifferentialPolynomials

def evaluate (v : List ℕ → ℝ) (f : ℕ → ℝ) (w : ℕ → ℕ → ℕ → ℝ) :=
  w 12 12 0 * v [2,2,2,2,2,2,2,2,2,2,2,2] * (factor f 0 12) +
  w 11 10 1 * v [2,2,2,2,2,2,2,2,2,2,3] * (factor f 0 10 * factor f 1 1) +
  w 10 9 0 * v [2,2,2,2,2,2,2,2,2,4] * (factor f 0 9 * factor f 2 1) +
  w 10 8 2 * v [2,2,2,2,2,2,2,2,3,3] * (factor f 0 8 * factor f 1 2) +
  w 9 8 0 * v [2,2,2,2,2,2,2,2,5] * (factor f 0 8 * factor f 3 1) +
  w 9 7 1 * v [2,2,2,2,2,2,2,3,4] * (factor f 0 7 * factor f 1 1 * factor f 2 1) +
  w 8 7 0 * v [2,2,2,2,2,2,2,6] * (factor f 0 7 * factor f 4 1) +
  w 9 6 3 * v [2,2,2,2,2,2,3,3,3] * (factor f 0 6 * factor f 1 3) +
  w 8 6 1 * v [2,2,2,2,2,2,3,5] * (factor f 0 6 * factor f 1 1 * factor f 3 1) +
  w 8 6 0 * v [2,2,2,2,2,2,4,4] * (factor f 0 6 * factor f 2 2) +
  w 7 6 0 * v [2,2,2,2,2,2,7] * (factor f 0 6 * factor f 5 1) +
  w 8 5 2 * v [2,2,2,2,2,3,3,4] * (factor f 0 5 * factor f 1 2 * factor f 2 1) +
  w 7 5 1 * v [2,2,2,2,2,3,6] * (factor f 0 5 * factor f 1 1 * factor f 4 1) +
  w 7 5 0 * v [2,2,2,2,2,4,5] * (factor f 0 5 * factor f 2 1 * factor f 3 1) +
  w 6 5 0 * v [2,2,2,2,2,8] * (factor f 0 5 * factor f 6 1) +
  w 8 4 4 * v [2,2,2,2,3,3,3,3] * (factor f 0 4 * factor f 1 4) +
  w 7 4 2 * v [2,2,2,2,3,3,5] * (factor f 0 4 * factor f 1 2 * factor f 3 1) +
  w 7 4 1 * v [2,2,2,2,3,4,4] * (factor f 0 4 * factor f 1 1 * factor f 2 2) +
  w 6 4 1 * v [2,2,2,2,3,7] * (factor f 0 4 * factor f 1 1 * factor f 5 1) +
  w 6 4 0 * v [2,2,2,2,4,6] * (factor f 0 4 * factor f 2 1 * factor f 4 1) +
  w 6 4 0 * v [2,2,2,2,5,5] * (factor f 0 4 * factor f 3 2) +
  w 5 4 0 * v [2,2,2,2,9] * (factor f 0 4 * factor f 7 1) +
  w 7 3 3 * v [2,2,2,3,3,3,4] * (factor f 0 3 * factor f 1 3 * factor f 2 1) +
  w 6 3 2 * v [2,2,2,3,3,6] * (factor f 0 3 * factor f 1 2 * factor f 4 1) +
  w 6 3 1 * v [2,2,2,3,4,5] * (factor f 0 3 * factor f 1 1 * factor f 2 1 * factor f 3 1) +
  w 5 3 1 * v [2,2,2,3,8] * (factor f 0 3 * factor f 1 1 * factor f 6 1) +
  w 6 3 0 * v [2,2,2,4,4,4] * (factor f 0 3 * factor f 2 3) +
  w 5 3 0 * v [2,2,2,4,7] * (factor f 0 3 * factor f 2 1 * factor f 5 1) +
  w 5 3 0 * v [2,2,2,5,6] * (factor f 0 3 * factor f 3 1 * factor f 4 1) +
  w 4 3 0 * v [2,2,2,10] * (factor f 0 3 * factor f 8 1) +
  w 7 2 5 * v [2,2,3,3,3,3,3] * (factor f 0 2 * factor f 1 5) +
  w 6 2 3 * v [2,2,3,3,3,5] * (factor f 0 2 * factor f 1 3 * factor f 3 1) +
  w 6 2 2 * v [2,2,3,3,4,4] * (factor f 0 2 * factor f 1 2 * factor f 2 2) +
  w 5 2 2 * v [2,2,3,3,7] * (factor f 0 2 * factor f 1 2 * factor f 5 1) +
  w 5 2 1 * v [2,2,3,4,6] * (factor f 0 2 * factor f 1 1 * factor f 2 1 * factor f 4 1) +
  w 5 2 1 * v [2,2,3,5,5] * (factor f 0 2 * factor f 1 1 * factor f 3 2) +
  w 4 2 1 * v [2,2,3,9] * (factor f 0 2 * factor f 1 1 * factor f 7 1) +
  w 5 2 0 * v [2,2,4,4,5] * (factor f 0 2 * factor f 2 2 * factor f 3 1) +
  w 4 2 0 * v [2,2,4,8] * (factor f 0 2 * factor f 2 1 * factor f 6 1) +
  w 4 2 0 * v [2,2,5,7] * (factor f 0 2 * factor f 3 1 * factor f 5 1) +
  w 4 2 0 * v [2,2,6,6] * (factor f 0 2 * factor f 4 2) +
  w 3 2 0 * v [2,2,11] * (factor f 0 2 * factor f 9 1) +
  w 6 1 4 * v [2,3,3,3,3,4] * (factor f 0 1 * factor f 1 4 * factor f 2 1) +
  w 5 1 3 * v [2,3,3,3,6] * (factor f 0 1 * factor f 1 3 * factor f 4 1) +
  w 5 1 2 * v [2,3,3,4,5] * (factor f 0 1 * factor f 1 2 * factor f 2 1 * factor f 3 1) +
  w 4 1 2 * v [2,3,3,8] * (factor f 0 1 * factor f 1 2 * factor f 6 1) +
  w 5 1 1 * v [2,3,4,4,4] * (factor f 0 1 * factor f 1 1 * factor f 2 3) +
  w 4 1 1 * v [2,3,4,7] * (factor f 0 1 * factor f 1 1 * factor f 2 1 * factor f 5 1) +
  w 4 1 1 * v [2,3,5,6] * (factor f 0 1 * factor f 1 1 * factor f 3 1 * factor f 4 1) +
  w 3 1 1 * v [2,3,10] * (factor f 0 1 * factor f 1 1 * factor f 8 1) +
  w 4 1 0 * v [2,4,4,6] * (factor f 0 1 * factor f 2 2 * factor f 4 1) +
  w 4 1 0 * v [2,4,5,5] * (factor f 0 1 * factor f 2 1 * factor f 3 2) +
  w 3 1 0 * v [2,4,9] * (factor f 0 1 * factor f 2 1 * factor f 7 1) +
  w 3 1 0 * v [2,5,8] * (factor f 0 1 * factor f 3 1 * factor f 6 1) +
  w 3 1 0 * v [2,6,7] * (factor f 0 1 * factor f 4 1 * factor f 5 1) +
  w 2 1 0 * v [2,12] * (factor f 0 1 * factor f 10 1) +
  w 6 0 6 * v [3,3,3,3,3,3] * (factor f 1 6) +
  w 5 0 4 * v [3,3,3,3,5] * (factor f 1 4 * factor f 3 1) +
  w 5 0 3 * v [3,3,3,4,4] * (factor f 1 3 * factor f 2 2) +
  w 4 0 3 * v [3,3,3,7] * (factor f 1 3 * factor f 5 1) +
  w 4 0 2 * v [3,3,4,6] * (factor f 1 2 * factor f 2 1 * factor f 4 1) +
  w 4 0 2 * v [3,3,5,5] * (factor f 1 2 * factor f 3 2) +
  w 3 0 2 * v [3,3,9] * (factor f 1 2 * factor f 7 1) +
  w 4 0 1 * v [3,4,4,5] * (factor f 1 1 * factor f 2 2 * factor f 3 1) +
  w 3 0 1 * v [3,4,8] * (factor f 1 1 * factor f 2 1 * factor f 6 1) +
  w 3 0 1 * v [3,5,7] * (factor f 1 1 * factor f 3 1 * factor f 5 1) +
  w 3 0 1 * v [3,6,6] * (factor f 1 1 * factor f 4 2) +
  w 2 0 1 * v [3,11] * (factor f 1 1 * factor f 9 1) +
  w 4 0 0 * v [4,4,4,4] * (factor f 2 4) +
  w 3 0 0 * v [4,4,7] * (factor f 2 2 * factor f 5 1) +
  w 3 0 0 * v [4,5,6] * (factor f 2 1 * factor f 3 1 * factor f 4 1) +
  w 2 0 0 * v [4,10] * (factor f 2 1 * factor f 8 1) +
  w 3 0 0 * v [5,5,5] * (factor f 3 3) +
  w 2 0 0 * v [5,9] * (factor f 3 1 * factor f 7 1) +
  w 2 0 0 * v [6,8] * (factor f 4 1 * factor f 6 1) +
  w 2 0 0 * v [7,7] * (factor f 5 2) +
  w 1 0 0 * v [13] * (factor f 11 1)

set_option maxHeartbeats 15000000 in
-- Expand the twelve multiplicities in each background.
set_option maxRecDepth 16384 in
theorem evaluate_eq (v : List ℕ → ℝ) (f : ℕ → ℝ) (w : ℕ → ℕ → ℕ → ℝ) :
    evaluate v f w = reading v f w := by
  rw [reading,backgrounds_twelve,List.sum_toFinset _ entries_nodup]
  simp only [entries,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,
    Finset.univ_eq_empty,Finset.prod_empty,Finset.sum_empty,Matrix.cons_val_zero,
    Matrix.cons_val_succ,factor_zero,mul_one,one_mul,zero_add]
  simp only [evaluate,add_assoc,mul_assoc]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.FifthAxis
