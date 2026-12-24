import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticLongJet
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticLongEntries

/-! All backgrounds with at most four points in the fourth homogeneous coefficient. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Universal Polynomial

set_option maxHeartbeats 4500000 in
-- Specialize the complete list of short backgrounds in genus 4.
set_option maxRecDepth 8192 in
theorem big4 (P : PsiTheory) (a : ℝ) :
    signed P 4 [3,3,3,4] * pick 4 4 (factor a 1 3 * factor a 2 1) +
    signed P 4 [2,3,4,4] * pick 4 4 (factor a 0 1 * factor a 1 1 * factor a 2 2) +
    signed P 4 [4,4,4] * pick 4 3 (factor a 2 3) +
    signed P 4 [2,3,3,5] * pick 4 4 (factor a 0 1 * factor a 1 2 * factor a 3 1) +
    signed P 4 [2,2,4,5] * pick 4 4 (factor a 0 2 * factor a 2 1 * factor a 3 1) +
    signed P 4 [3,4,5] * pick 4 3 (factor a 1 1 * factor a 2 1 * factor a 3 1) +
    signed P 4 [2,5,5] * pick 4 3 (factor a 0 1 * factor a 3 2) +
    signed P 4 [2,2,3,6] * pick 4 4 (factor a 0 2 * factor a 1 1 * factor a 4 1) +
    signed P 4 [3,3,6] * pick 4 3 (factor a 1 2 * factor a 4 1) +
    signed P 4 [2,4,6] * pick 4 3 (factor a 0 1 * factor a 2 1 * factor a 4 1) +
    signed P 4 [5,6] * pick 4 2 (factor a 3 1 * factor a 4 1) +
    signed P 4 [2,2,2,7] * pick 4 4 (factor a 0 3 * factor a 5 1) +
    signed P 4 [2,3,7] * pick 4 3 (factor a 0 1 * factor a 1 1 * factor a 5 1) +
    signed P 4 [4,7] * pick 4 2 (factor a 2 1 * factor a 5 1) +
    signed P 4 [2,2,8] * pick 4 3 (factor a 0 2 * factor a 6 1) +
    signed P 4 [3,8] * pick 4 2 (factor a 1 1 * factor a 6 1) +
    signed P 4 [2,9] * pick 4 2 (factor a 0 1 * factor a 7 1) +
    signed P 4 [10] * pick 4 1 (factor a 8 1) = 0 := by
  have h := quad P 4 (by decide) a
  change ∑ l ∈ (backgrounds 9).filter (fun l => (∑ i, l i) ≤ 4), entry P 4 4 a l = 0 at h
  rw [long4_eq,List.sum_toFinset _ long4_nodup] at h
  simp only [entry,long4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Finset.univ_eq_empty,
    Finset.prod_empty,Finset.sum_empty,Matrix.cons_val_zero,Matrix.cons_val_succ,factor_zero,
    mul_one,one_mul,zero_add] at h
  simp only [add_assoc,mul_assoc]
  exact h

set_option maxHeartbeats 4500000 in
-- Specialize the complete list of short backgrounds in genus 5.
set_option maxRecDepth 8192 in
theorem big5 (P : PsiTheory) (a : ℝ) :
    signed P 5 [4,4,4,4] * pick 4 4 (factor a 2 4) +
    signed P 5 [3,4,4,5] * pick 4 4 (factor a 1 1 * factor a 2 2 * factor a 3 1) +
    signed P 5 [3,3,5,5] * pick 4 4 (factor a 1 2 * factor a 3 2) +
    signed P 5 [2,4,5,5] * pick 4 4 (factor a 0 1 * factor a 2 1 * factor a 3 2) +
    signed P 5 [5,5,5] * pick 4 3 (factor a 3 3) +
    signed P 5 [3,3,4,6] * pick 4 4 (factor a 1 2 * factor a 2 1 * factor a 4 1) +
    signed P 5 [2,4,4,6] * pick 4 4 (factor a 0 1 * factor a 2 2 * factor a 4 1) +
    signed P 5 [2,3,5,6] * pick 4 4 (factor a 0 1 * factor a 1 1 * factor a 3 1 * factor a 4 1) +
    signed P 5 [4,5,6] * pick 4 3 (factor a 2 1 * factor a 3 1 * factor a 4 1) +
    signed P 5 [2,2,6,6] * pick 4 4 (factor a 0 2 * factor a 4 2) +
    signed P 5 [3,6,6] * pick 4 3 (factor a 1 1 * factor a 4 2) +
    signed P 5 [3,3,3,7] * pick 4 4 (factor a 1 3 * factor a 5 1) +
    signed P 5 [2,3,4,7] * pick 4 4 (factor a 0 1 * factor a 1 1 * factor a 2 1 * factor a 5 1) +
    signed P 5 [4,4,7] * pick 4 3 (factor a 2 2 * factor a 5 1) +
    signed P 5 [2,2,5,7] * pick 4 4 (factor a 0 2 * factor a 3 1 * factor a 5 1) +
    signed P 5 [3,5,7] * pick 4 3 (factor a 1 1 * factor a 3 1 * factor a 5 1) +
    signed P 5 [2,6,7] * pick 4 3 (factor a 0 1 * factor a 4 1 * factor a 5 1) +
    signed P 5 [7,7] * pick 4 2 (factor a 5 2) +
    signed P 5 [2,3,3,8] * pick 4 4 (factor a 0 1 * factor a 1 2 * factor a 6 1) +
    signed P 5 [2,2,4,8] * pick 4 4 (factor a 0 2 * factor a 2 1 * factor a 6 1) +
    signed P 5 [3,4,8] * pick 4 3 (factor a 1 1 * factor a 2 1 * factor a 6 1) +
    signed P 5 [2,5,8] * pick 4 3 (factor a 0 1 * factor a 3 1 * factor a 6 1) +
    signed P 5 [6,8] * pick 4 2 (factor a 4 1 * factor a 6 1) +
    signed P 5 [2,2,3,9] * pick 4 4 (factor a 0 2 * factor a 1 1 * factor a 7 1) +
    signed P 5 [3,3,9] * pick 4 3 (factor a 1 2 * factor a 7 1) +
    signed P 5 [2,4,9] * pick 4 3 (factor a 0 1 * factor a 2 1 * factor a 7 1) +
    signed P 5 [5,9] * pick 4 2 (factor a 3 1 * factor a 7 1) +
    signed P 5 [2,2,2,10] * pick 4 4 (factor a 0 3 * factor a 8 1) +
    signed P 5 [2,3,10] * pick 4 3 (factor a 0 1 * factor a 1 1 * factor a 8 1) +
    signed P 5 [4,10] * pick 4 2 (factor a 2 1 * factor a 8 1) +
    signed P 5 [2,2,11] * pick 4 3 (factor a 0 2 * factor a 9 1) +
    signed P 5 [3,11] * pick 4 2 (factor a 1 1 * factor a 9 1) +
    signed P 5 [2,12] * pick 4 2 (factor a 0 1 * factor a 10 1) +
    signed P 5 [13] * pick 4 1 (factor a 11 1) = 0 := by
  have h := quad P 5 (by decide) a
  change ∑ l ∈ (backgrounds 12).filter (fun l => (∑ i, l i) ≤ 4), entry P 5 4 a l = 0 at h
  rw [long5_eq,List.sum_toFinset _ long5_nodup] at h
  simp only [entry,long5,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Finset.univ_eq_empty,
    Finset.prod_empty,Finset.sum_empty,Matrix.cons_val_zero,Matrix.cons_val_succ,factor_zero,
    mul_one,one_mul,zero_add] at h
  simp only [add_assoc,mul_assoc]
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
