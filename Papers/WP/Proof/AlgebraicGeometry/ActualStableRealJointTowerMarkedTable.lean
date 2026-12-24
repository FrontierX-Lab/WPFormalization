import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedGap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticFullTables

/-! Coefficients of the marked characteristic with the top length removed. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Universal Polynomial WP.Analysis.DifferentialPolynomials

private theorem marked_line (g : ℕ) (hg : 3 ≤ g)
    (hx : ∀ i : ℕ, mixedGap topologicalPsiTheory g (1 :: List.replicate i 0) ((3*g-3)+i) = 0)
    (n : ℕ) (hn : n ≤ 6) (a : ℝ) :
    ∑ l ∈ (backgrounds (3*g-3)).filter (fun l => (∑ i, l i) ≤ 6),
      ((n : ℝ) - (∑ i, l i : ℕ)) * entry topologicalPsiTheory g n a l = 0 := by
  let P := topologicalPsiTheory
  have he : ∑ l ∈ backgrounds (3*g-3),
      (C (C ((n : ℝ)-2)) * term P g l - markedTerm P g l) = 0 := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,cancel_backgrounds P g hg,
      marked_cancel P g hg hx,mul_zero,sub_zero]
  have h := congrArg (fun p => (line a p).coeff n) he
  have hm (c : ℝ) (l : Fin (3*g-3) → ℕ) :
      (line a (C (C c) * term P g l)).coeff n = c * entry P g n a l := by
    rw [map_mul,line_C,coeff_C_mul,line_term]
  simp only [map_sum,map_zero,finsetSum_coeff,markedTerm,map_sub (line a),
    coeff_sub,hm,coeff_zero,backgroundDegrees_length] at h
  simp_rw [← sub_mul,sub_sub_sub_cancel_right] at h
  rw [← h]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro l hl hy
  have he : ¬ (∑ i, l i) ≤ n := fun ht =>
    hy (Finset.mem_filter.mpr ⟨hl,ht.trans hn⟩)
  simp [entry,pick,he]

set_option maxHeartbeats 8500000 in
-- Specialize the complete list of short backgrounds in genus 4.
set_option maxRecDepth 16384 in
theorem marked_table4
    (hx : ∀ i : ℕ, mixedGap topologicalPsiTheory 4 (1 :: List.replicate i 0) ((3*4-3)+i) = 0) (n :
      ℕ) (hn : n ≤ 6) (a : ℝ) :
    ((n : ℝ) - ((6 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [2,2,2,3,3,3] * pick n 6 (factor a 0
      3 * factor a 1 3) +
    ((n : ℝ) - ((5 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [2,3,3,3,3] * pick n 5 (factor a 0 1
      * factor a 1 4) +
    ((n : ℝ) - ((6 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [2,2,2,2,3,4] * pick n 6 (factor a 0
      4 * factor a 1 1 * factor a 2 1) +
    ((n : ℝ) - ((5 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [2,2,3,3,4] * pick n 5 (factor a 0 2
      * factor a 1 2 * factor a 2 1) +
    ((n : ℝ) - ((4 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [3,3,3,4] * pick n 4 (factor a 1 3 *
      factor a 2 1) +
    ((n : ℝ) - ((5 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [2,2,2,4,4] * pick n 5 (factor a 0 3
      * factor a 2 2) +
    ((n : ℝ) - ((4 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [2,3,4,4] * pick n 4 (factor a 0 1 *
      factor a 1 1 * factor a 2 2) +
    ((n : ℝ) - ((3 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [4,4,4] * pick n 3 (factor a 2 3) +
    ((n : ℝ) - ((6 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [2,2,2,2,2,5] * pick n 6 (factor a 0
      5 * factor a 3 1) +
    ((n : ℝ) - ((5 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [2,2,2,3,5] * pick n 5 (factor a 0 3
      * factor a 1 1 * factor a 3 1) +
    ((n : ℝ) - ((4 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [2,3,3,5] * pick n 4 (factor a 0 1 *
      factor a 1 2 * factor a 3 1) +
    ((n : ℝ) - ((4 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [2,2,4,5] * pick n 4 (factor a 0 2 *
      factor a 2 1 * factor a 3 1) +
    ((n : ℝ) - ((3 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [3,4,5] * pick n 3 (factor a 1 1 *
      factor a 2 1 * factor a 3 1) +
    ((n : ℝ) - ((3 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [2,5,5] * pick n 3 (factor a 0 1 *
      factor a 3 2) +
    ((n : ℝ) - ((5 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [2,2,2,2,6] * pick n 5 (factor a 0 4
      * factor a 4 1) +
    ((n : ℝ) - ((4 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [2,2,3,6] * pick n 4 (factor a 0 2 *
      factor a 1 1 * factor a 4 1) +
    ((n : ℝ) - ((3 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [3,3,6] * pick n 3 (factor a 1 2 *
      factor a 4 1) +
    ((n : ℝ) - ((3 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [2,4,6] * pick n 3 (factor a 0 1 *
      factor a 2 1 * factor a 4 1) +
    ((n : ℝ) - ((2 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [5,6] * pick n 2 (factor a 3 1 *
      factor a 4 1) +
    ((n : ℝ) - ((4 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [2,2,2,7] * pick n 4 (factor a 0 3 *
      factor a 5 1) +
    ((n : ℝ) - ((3 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [2,3,7] * pick n 3 (factor a 0 1 *
      factor a 1 1 * factor a 5 1) +
    ((n : ℝ) - ((2 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [4,7] * pick n 2 (factor a 2 1 *
      factor a 5 1) +
    ((n : ℝ) - ((3 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [2,2,8] * pick n 3 (factor a 0 2 *
      factor a 6 1) +
    ((n : ℝ) - ((2 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [3,8] * pick n 2 (factor a 1 1 *
      factor a 6 1) +
    ((n : ℝ) - ((2 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [2,9] * pick n 2 (factor a 0 1 *
      factor a 7 1) +
    ((n : ℝ) - ((1 : ℕ) : ℝ)) * signed topologicalPsiTheory 4 [10] * pick n 1 (factor a 8 1) = 0 :=
      by
  have h := marked_line 4 (by decide) hx n hn a
  change ∑ l ∈ (backgrounds 9).filter (fun l => (∑ i, l i) ≤ 6), ((n : ℝ) - (∑ i, l i : ℕ)) * entry
      topologicalPsiTheory 4 n a l = 0 at h
  rw [full4_eq,List.sum_toFinset _ full4_nodup] at h
  simp only [entry,full4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Finset.univ_eq_empty,
    Finset.prod_empty,Finset.sum_empty,Matrix.cons_val_zero,Matrix.cons_val_succ,factor_zero,
    mul_one,one_mul,zero_add] at h
  simp only [add_assoc,mul_assoc]
  exact h

set_option maxHeartbeats 8500000 in
-- Specialize the complete list of short backgrounds in genus 5.
set_option maxRecDepth 16384 in
theorem marked_table5
    (hx : ∀ i : ℕ, mixedGap topologicalPsiTheory 5 (1 :: List.replicate i 0) ((3*5-3)+i) = 0) (n :
      ℕ) (hn : n ≤ 6) (a : ℝ) :
    ((n : ℝ) - ((6 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [3,3,3,3,3,3] * pick n 6 (factor a 1
      6) +
    ((n : ℝ) - ((6 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,3,3,3,3,4] * pick n 6 (factor a 0
      1 * factor a 1 4 * factor a 2 1) +
    ((n : ℝ) - ((6 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,2,3,3,4,4] * pick n 6 (factor a 0
      2 * factor a 1 2 * factor a 2 2) +
    ((n : ℝ) - ((5 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [3,3,3,4,4] * pick n 5 (factor a 1 3
      * factor a 2 2) +
    ((n : ℝ) - ((6 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,2,2,4,4,4] * pick n 6 (factor a 0
      3 * factor a 2 3) +
    ((n : ℝ) - ((5 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,3,4,4,4] * pick n 5 (factor a 0 1
      * factor a 1 1 * factor a 2 3) +
    ((n : ℝ) - ((4 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [4,4,4,4] * pick n 4 (factor a 2 4) +
    ((n : ℝ) - ((6 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,2,3,3,3,5] * pick n 6 (factor a 0
      2 * factor a 1 3 * factor a 3 1) +
    ((n : ℝ) - ((5 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [3,3,3,3,5] * pick n 5 (factor a 1 4
      * factor a 3 1) +
    ((n : ℝ) - ((6 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,2,2,3,4,5] * pick n 6
      (factor a 0 3 * factor a 1 1 * factor a 2 1 * factor a 3 1) +
    ((n : ℝ) - ((5 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,3,3,4,5] * pick n 5 (factor a 0 1
      * factor a 1 2 * factor a 2 1 * factor a 3 1) +
    ((n : ℝ) - ((5 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,2,4,4,5] * pick n 5 (factor a 0 2
      * factor a 2 2 * factor a 3 1) +
    ((n : ℝ) - ((4 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [3,4,4,5] * pick n 4 (factor a 1 1 *
      factor a 2 2 * factor a 3 1) +
    ((n : ℝ) - ((6 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,2,2,2,5,5] * pick n 6 (factor a 0
      4 * factor a 3 2) +
    ((n : ℝ) - ((5 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,2,3,5,5] * pick n 5 (factor a 0 2
      * factor a 1 1 * factor a 3 2) +
    ((n : ℝ) - ((4 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [3,3,5,5] * pick n 4 (factor a 1 2 *
      factor a 3 2) +
    ((n : ℝ) - ((4 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,4,5,5] * pick n 4 (factor a 0 1 *
      factor a 2 1 * factor a 3 2) +
    ((n : ℝ) - ((3 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [5,5,5] * pick n 3 (factor a 3 3) +
    ((n : ℝ) - ((6 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,2,2,3,3,6] * pick n 6 (factor a 0
      3 * factor a 1 2 * factor a 4 1) +
    ((n : ℝ) - ((5 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,3,3,3,6] * pick n 5 (factor a 0 1
      * factor a 1 3 * factor a 4 1) +
    ((n : ℝ) - ((6 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,2,2,2,4,6] * pick n 6 (factor a 0
      4 * factor a 2 1 * factor a 4 1) +
    ((n : ℝ) - ((5 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,2,3,4,6] * pick n 5 (factor a 0 2
      * factor a 1 1 * factor a 2 1 * factor a 4 1) +
    ((n : ℝ) - ((4 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [3,3,4,6] * pick n 4 (factor a 1 2 *
      factor a 2 1 * factor a 4 1) +
    ((n : ℝ) - ((4 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,4,4,6] * pick n 4 (factor a 0 1 *
      factor a 2 2 * factor a 4 1) +
    ((n : ℝ) - ((5 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,2,2,5,6] * pick n 5 (factor a 0 3
      * factor a 3 1 * factor a 4 1) +
    ((n : ℝ) - ((4 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,3,5,6] * pick n 4 (factor a 0 1 *
      factor a 1 1 * factor a 3 1 * factor a 4 1) +
    ((n : ℝ) - ((3 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [4,5,6] * pick n 3 (factor a 2 1 *
      factor a 3 1 * factor a 4 1) +
    ((n : ℝ) - ((4 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,2,6,6] * pick n 4 (factor a 0 2 *
      factor a 4 2) +
    ((n : ℝ) - ((3 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [3,6,6] * pick n 3 (factor a 1 1 *
      factor a 4 2) +
    ((n : ℝ) - ((6 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,2,2,2,3,7] * pick n 6 (factor a 0
      4 * factor a 1 1 * factor a 5 1) +
    ((n : ℝ) - ((5 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,2,3,3,7] * pick n 5 (factor a 0 2
      * factor a 1 2 * factor a 5 1) +
    ((n : ℝ) - ((4 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [3,3,3,7] * pick n 4 (factor a 1 3 *
      factor a 5 1) +
    ((n : ℝ) - ((5 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,2,2,4,7] * pick n 5 (factor a 0 3
      * factor a 2 1 * factor a 5 1) +
    ((n : ℝ) - ((4 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,3,4,7] * pick n 4 (factor a 0 1 *
      factor a 1 1 * factor a 2 1 * factor a 5 1) +
    ((n : ℝ) - ((3 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [4,4,7] * pick n 3 (factor a 2 2 *
      factor a 5 1) +
    ((n : ℝ) - ((4 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,2,5,7] * pick n 4 (factor a 0 2 *
      factor a 3 1 * factor a 5 1) +
    ((n : ℝ) - ((3 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [3,5,7] * pick n 3 (factor a 1 1 *
      factor a 3 1 * factor a 5 1) +
    ((n : ℝ) - ((3 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,6,7] * pick n 3 (factor a 0 1 *
      factor a 4 1 * factor a 5 1) +
    ((n : ℝ) - ((2 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [7,7] * pick n 2 (factor a 5 2) +
    ((n : ℝ) - ((6 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,2,2,2,2,8] * pick n 6 (factor a 0
      5 * factor a 6 1) +
    ((n : ℝ) - ((5 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,2,2,3,8] * pick n 5 (factor a 0 3
      * factor a 1 1 * factor a 6 1) +
    ((n : ℝ) - ((4 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,3,3,8] * pick n 4 (factor a 0 1 *
      factor a 1 2 * factor a 6 1) +
    ((n : ℝ) - ((4 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,2,4,8] * pick n 4 (factor a 0 2 *
      factor a 2 1 * factor a 6 1) +
    ((n : ℝ) - ((3 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [3,4,8] * pick n 3 (factor a 1 1 *
      factor a 2 1 * factor a 6 1) +
    ((n : ℝ) - ((3 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,5,8] * pick n 3 (factor a 0 1 *
      factor a 3 1 * factor a 6 1) +
    ((n : ℝ) - ((2 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [6,8] * pick n 2 (factor a 4 1 *
      factor a 6 1) +
    ((n : ℝ) - ((5 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,2,2,2,9] * pick n 5 (factor a 0 4
      * factor a 7 1) +
    ((n : ℝ) - ((4 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,2,3,9] * pick n 4 (factor a 0 2 *
      factor a 1 1 * factor a 7 1) +
    ((n : ℝ) - ((3 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [3,3,9] * pick n 3 (factor a 1 2 *
      factor a 7 1) +
    ((n : ℝ) - ((3 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,4,9] * pick n 3 (factor a 0 1 *
      factor a 2 1 * factor a 7 1) +
    ((n : ℝ) - ((2 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [5,9] * pick n 2 (factor a 3 1 *
      factor a 7 1) +
    ((n : ℝ) - ((4 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,2,2,10] * pick n 4 (factor a 0 3 *
      factor a 8 1) +
    ((n : ℝ) - ((3 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,3,10] * pick n 3 (factor a 0 1 *
      factor a 1 1 * factor a 8 1) +
    ((n : ℝ) - ((2 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [4,10] * pick n 2 (factor a 2 1 *
      factor a 8 1) +
    ((n : ℝ) - ((3 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,2,11] * pick n 3 (factor a 0 2 *
      factor a 9 1) +
    ((n : ℝ) - ((2 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [3,11] * pick n 2 (factor a 1 1 *
      factor a 9 1) +
    ((n : ℝ) - ((2 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [2,12] * pick n 2 (factor a 0 1 *
      factor a 10 1) +
    ((n : ℝ) - ((1 : ℕ) : ℝ)) * signed topologicalPsiTheory 5 [13] * pick n 1 (factor a 11 1) = 0
      := by
  have h := marked_line 5 (by decide) hx n hn a
  change ∑ l ∈ (backgrounds 12).filter (fun l => (∑ i, l i) ≤ 6), ((n : ℝ) - (∑ i, l i : ℕ)) *
      entry topologicalPsiTheory 5 n a l = 0 at h
  rw [full5_eq,List.sum_toFinset _ full5_nodup] at h
  simp only [entry,full5,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Finset.univ_eq_empty,
    Finset.prod_empty,Finset.sum_empty,Matrix.cons_val_zero,Matrix.cons_val_succ,factor_zero,
    mul_one,one_mul,zero_add] at h
  simp only [add_assoc,mul_assoc]
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
