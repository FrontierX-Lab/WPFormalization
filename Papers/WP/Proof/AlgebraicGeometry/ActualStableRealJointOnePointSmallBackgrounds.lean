import Papers.WP.Proof.External.Classical.ActualTeissierFromOneRow
import Papers.WP.Proof.Intersection.PrimitiveGenusTwo
import Papers.WP.Proof.Intersection.ShiftedRecursion

/-! Enumerate exactly the background multiplicities up to the one-point dimension in genus two. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint

open WP.External WP.NefFoundations

theorem backgrounds_0 : backgrounds 0 =
    {![]} := by
  ext l
  rw [mem_backgrounds_iff]
  simp [funext_iff]

theorem backgrounds_1 : backgrounds 1 =
    {![1]} := by
  ext l
  rw [mem_backgrounds_iff]
  simp only [Finset.mem_singleton, funext_iff,
    Fin.forall_fin_succ, Fin.sum_univ_succ]
  norm_num

theorem backgrounds_2 : backgrounds 2 =
    {![2,0], ![0,1]} := by
  ext l
  rw [mem_backgrounds_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, funext_iff,
    Fin.forall_fin_succ, Fin.sum_univ_succ]
  norm_num
  omega

theorem backgrounds_3 : backgrounds 3 =
    {![3,0,0], ![1,1,0], ![0,0,1]} := by
  ext l
  rw [mem_backgrounds_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, funext_iff,
    Fin.forall_fin_succ, Fin.sum_univ_succ]
  norm_num
  omega

theorem backgrounds_4 : backgrounds 4 =
    {![4,0,0,0], ![2,1,0,0], ![0,2,0,0], ![1,0,1,0], ![0,0,0,1]} := by
  ext l
  rw [mem_backgrounds_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, funext_iff,
    Fin.forall_fin_succ, Fin.sum_univ_succ]
  norm_num
  by_cases h : l 2 = 0 <;> omega

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint
