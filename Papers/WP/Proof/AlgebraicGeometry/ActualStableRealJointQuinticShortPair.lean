import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticShortValues

/-! The individual two-three cuts and an independent measured combination of the last pair. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal
open WP.Analysis.DifferentialPolynomials

namespace Sixteen

private def lowerSide (d : List ℤ) :=
  if d.sum = 5 + d.length then geometricPsi 2 (0 :: 0 :: d) else 0

private theorem restrict_side (d : List ℤ) : geometricPsi 2 (0 :: 0 :: d) = lowerSide d := by
  unfold lowerSide
  split
  · rfl
  · next h =>
      apply geometricPsi_vanish
      right
      right
      simp only [List.sum_cons,zero_add,List.length_cons,Nat.cast_add,Nat.cast_one]
      omega

private theorem two_cut (L : List ℤ) :
    cut geometricPsi 5 L 2 =
      ∑ I ∈ (Finset.range L.length).powerset,
        lowerSide (selected L I) *
          geometricPsi 3 (0 :: 0 :: selected L (Finset.range L.length \ I)) := by
  unfold cut
  apply Finset.sum_congr rfl
  intro I _
  simp only [List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append]
  rw [restrict_side]

set_option maxHeartbeats 3200000 in
-- Count all assignments of the marked labels, including repeated exponents.
theorem two_three_cuts :
    cut geometricPsi 5 [6,5,5] 2 = geometricPsi 3 [0,0,5,5] / 1152 ∧
    cut geometricPsi 5 [7,5,4] 2 = 0 ∧
    cut geometricPsi 5 [7,6,3] 2 = geometricPsi 3 [0,0,7,3] / 1152 ∧
    cut geometricPsi 5 [8,4,4] 2 = 0 ∧
    cut geometricPsi 5 [8,5,3] 2 = 0 ∧
    cut geometricPsi 5 [8,6,2] 2 = 11 / 39813120 ∧
    cut geometricPsi 5 [9,4,3] 2 = 17 / 79626240 ∧
    cut geometricPsi 5 [9,5,2] 2 = 1 / 7464960 ∧
    cut geometricPsi 5 [9,6] 2 = 1 / 95551488 ∧
    cut geometricPsi 5 [10,3,3] 2 = 0 ∧
    cut geometricPsi 5 [10,4,2] 2 = 0 ∧
    cut geometricPsi 5 [10,5] 2 = 0 ∧
    cut geometricPsi 5 [11,3,2] 2 = 0 ∧
    cut geometricPsi 5 [11,4] 2 = 0 ∧
    cut geometricPsi 5 [12,2,2] 2 = 0 ∧
    cut geometricPsi 5 [12,3] 2 = 0 := by
  let T := topologicalPsiTheory
  obtain ⟨_,_,a,b,c,_,_,u,v⟩ := small_sides T
  have ha : geometricPsi 3 [0,0,8,2] = 11 / 34560 :=
    (narrow_agree T 3 _ ((narrow_twos 8 1 (.inr le_rfl)).zeros 2)).trans u
  have hb : geometricPsi 3 [0,0,9] = 1 / 82944 :=
    (narrow_agree T 3 _ ((narrow_twos 9 0 (.inr (by decide))).zeros 2)).trans v
  norm_num [two_cut,show Finset.range 2 = {0, 1} by decide,
    show Finset.range 3 = {0, 1, 2} by decide,Finset.sum_powerset_insert,
    List.filter,show ({1} : Finset ℕ).powerset = {∅,{1}} by decide,
    show ({2} : Finset ℕ).powerset = {∅,{2}} by decide,selected,
    show List.range 2 = [0, 1] by decide,show List.range 3 = [0, 1, 2] by decide,
    lowerSide,Cutting.psi_through_two T (g := 2) (by decide),a,b,c,ha,hb]
  constructor <;> ring

private theorem remove_zeros (x y : ℤ) :
    geometricPsi 3 [0,0,x,y] =
      geometricPsi 3 [x-2,y] + 2 * geometricPsi 3 [x-1,y-1] + geometricPsi 3 [x,y-2] := by
  have hn : geometricPsi 3 [-1,x,y] = 0 :=
    geometricPsi_vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))
  have hs (d : List ℤ) := geometricPsi_string 3 d (by unfold WP.Stable; omega)
  norm_num [hs,Finset.sum_range_succ,hn,sub_sub]
  ring

theorem measured_pair :
    geometricPsi 3 [0,0,5,5] + 4 * geometricPsi 3 [0,0,7,3] = 1123 / 241920 := by
  let P := topologicalPsiTheory
  obtain ⟨h7,h26,h35,h44,_⟩ := OnePointTop.three_primitives P
  obtain ⟨_,_,_,_,_,_,_,_,e,_⟩ := Cubic.solved P (Cubic.measured_rows P)
  simp [mixedGap,KMZ.mass,backgrounds_zero,backgroundDegrees,signed,defect] at e
  have h17 := geometricPsi_dilaton 3 [7] (by decide)
  norm_num [Cubic.single P 7,h7] at h17
  have h26' := (Cubic.six_values P).2.2.2.2.1.trans h26
  have flip (a b : ℤ) : geometricPsi 3 [a,b] = geometricPsi 3 [b,a] :=
    geometricPsi_symmetry 3 _ _ (List.Perm.swap _ _ [])
  norm_num [remove_zeros,flip 7 1,flip 6 2,flip 5 3]
  linarith only [h17,h26',e,h35,h44]

theorem measured_cuts :
    cut geometricPsi 5 [6,5,5] 2 + 4 * cut geometricPsi 5 [7,6,3] 2 =
      1123 / 278691840 := by
  obtain ⟨a,_,b,_⟩ := two_three_cuts
  rw [a,b]
  linear_combination measured_pair / 1152

theorem residual_cut :
    weightedResidual =
      251 / 107520 - 3456 * cut geometricPsi 5 [7,6,3] 2 := by
  rw [residual_two_integrals,two_three_cuts.2.2.1]
  linear_combination -3 / 4 * measured_pair

end Sixteen

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
