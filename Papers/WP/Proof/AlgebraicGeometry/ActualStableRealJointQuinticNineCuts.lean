import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticNineSides

/-! Exact separating terms on the nine geometric rows in genus five. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal
open WP.Analysis.DifferentialPolynomials

namespace Nine

private def factor (j : ℕ) (A : List ℤ) : ℝ :=
  if A.sum = 3 * (j : ℤ) - 1 + A.length then geometricPsi j (0 :: 0 :: A) else 0

private theorem restrict_factor (j : ℕ) (A : List ℤ) :
    geometricPsi j (0 :: 0 :: A) = factor j A := by
  unfold factor
  split
  · rfl
  · next h =>
      apply geometricPsi_vanish
      right
      right
      simp only [List.sum_cons,zero_add,List.length_cons,Nat.cast_add,Nat.cast_one]
      omega

private theorem geometric_cut (j : ℕ) (L : List ℤ) :
    cut geometricPsi 5 L j =
      ∑ I ∈ (Finset.range L.length).powerset,
        factor j (selected L I) *
          geometricPsi (5-j) (0 :: 0 :: selected L (Finset.range L.length \ I)) := by
  unfold cut
  apply Finset.sum_congr rfl
  intro I _
  simp only [List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append]
  rw [restrict_factor]

set_option maxHeartbeats 3000000 in
-- Count assignments of labelled points before collecting equal exponents.
private theorem split_655 :
    cut geometricPsi 5 [6,5,5] 1 = 0 := by
  let T := topologicalPsiTheory
  obtain ⟨a,b,c,d,e,_⟩ := Sixteen.small_sides T
  norm_num [geometric_cut,show Finset.range 3 = {0, 1, 2} by decide,
    Finset.sum_powerset_insert,List.filter,
    show ({2} : Finset ℕ).powerset = {∅,{2}} by decide,
    selected,show List.range 3 = [0, 1, 2] by decide,
    factor,Cutting.psi_through_two T (g := 1) (by decide),
    Cutting.psi_through_two T (g := 2) (by decide),a,b,c,d,e]

set_option maxHeartbeats 3000000 in
-- Count assignments of labelled points before collecting equal exponents.
private theorem split_862 :
    cut geometricPsi 5 [8,6,2] 1 = 0 := by
  let T := topologicalPsiTheory
  obtain ⟨a,b,c,d,e,_⟩ := Sixteen.small_sides T
  norm_num [geometric_cut,show Finset.range 3 = {0, 1, 2} by decide,
    Finset.sum_powerset_insert,List.filter,
    show ({2} : Finset ℕ).powerset = {∅,{2}} by decide,
    selected,show List.range 3 = [0, 1, 2] by decide,
    factor,Cutting.psi_through_two T (g := 1) (by decide),
    Cutting.psi_through_two T (g := 2) (by decide),a,b,c,d,e]

set_option maxHeartbeats 3000000 in
-- Count assignments of labelled points before collecting equal exponents.
private theorem split_7622 :
    cut geometricPsi 5 [7,6,2,2] 1 = 1 / 6 * geometricPsi 4 [0,0,7,6] ∧
    cut geometricPsi 5 [7,6,2,2] 2 = 1 / 1152 * geometricPsi 3 [0,0,7,2,2] := by
  let T := topologicalPsiTheory
  obtain ⟨a,b,c,d,e,_⟩ := Sixteen.small_sides T
  norm_num [geometric_cut,show Finset.range 4 = {0, 1, 2, 3} by decide,
    Finset.sum_powerset_insert,List.filter,
    show ({3} : Finset ℕ).powerset = {∅,{3}} by decide,
    selected,show List.range 4 = [0, 1, 2, 3] by decide,
    factor,Cutting.psi_through_two T (g := 1) (by decide),
    Cutting.psi_through_two T (g := 2) (by decide),a,b,c,d,e]

set_option maxHeartbeats 3000000 in
-- Count assignments of labelled points before collecting equal exponents.
private theorem split_6542 :
    cut geometricPsi 5 [6,5,4,2] 1 = 0 ∧
    cut geometricPsi 5 [6,5,4,2] 2 = 1 / 90 * geometricPsi 3 [0,0,6,4] + 1 / 1152 * geometricPsi
      3 [0,0,5,4,2] := by
  let T := topologicalPsiTheory
  obtain ⟨a,b,c,d,e,_⟩ := Sixteen.small_sides T
  norm_num [geometric_cut,show Finset.range 4 = {0, 1, 2, 3} by decide,
    Finset.sum_powerset_insert,List.filter,
    show ({3} : Finset ℕ).powerset = {∅,{3}} by decide,
    selected,show List.range 4 = [0, 1, 2, 3] by decide,
    factor,Cutting.psi_through_two T (g := 1) (by decide),
    Cutting.psi_through_two T (g := 2) (by decide),a,b,c,d,e]

set_option maxHeartbeats 3000000 in
-- Count assignments of labelled points before collecting equal exponents.
private theorem split_5444 :
    cut geometricPsi 5 [5,4,4,4] 1 = 0 ∧
    cut geometricPsi 5 [5,4,4,4] 2 = 0 := by
  let T := topologicalPsiTheory
  obtain ⟨a,b,c,d,e,_⟩ := Sixteen.small_sides T
  norm_num [geometric_cut,show Finset.range 4 = {0, 1, 2, 3} by decide,
    Finset.sum_powerset_insert,List.filter,
    show ({3} : Finset ℕ).powerset = {∅,{3}} by decide,
    selected,show List.range 4 = [0, 1, 2, 3] by decide,
    factor,Cutting.psi_through_two T (g := 1) (by decide),
    Cutting.psi_through_two T (g := 2) (by decide),a,b,c,d,e]

set_option maxHeartbeats 3000000 in
-- Count assignments of labelled points before collecting equal exponents.
private theorem split_75222 :
    cut geometricPsi 5 [7,5,2,2,2] 1 = 1 / 2 * geometricPsi 4 [0,0,7,5,2] ∧
    cut geometricPsi 5 [7,5,2,2,2] 2 = 1 / 30 * geometricPsi 3 [0,0,7,2,2] := by
  let T := topologicalPsiTheory
  obtain ⟨a,b,c,d,e,_⟩ := Sixteen.small_sides T
  norm_num [geometric_cut,show Finset.range 5 = {0, 1, 2, 3, 4} by decide,
    Finset.sum_powerset_insert,List.filter,
    show ({4} : Finset ℕ).powerset = {∅,{4}} by decide,
    selected,show List.range 5 = [0, 1, 2, 3, 4] by decide,
    factor,Cutting.psi_through_two T (g := 1) (by decide),
    Cutting.psi_through_two T (g := 2) (by decide),a,b,c,d,e]
  constructor <;> ring

set_option maxHeartbeats 3000000 in
-- Count assignments of labelled points before collecting equal exponents.
private theorem split_54432 :
    cut geometricPsi 5 [5,4,4,3,2] 1 = 1 / 24 * geometricPsi 4 [0,0,5,4,4,2] ∧
    cut geometricPsi 5 [5,4,4,3,2] 2 = 17 / 480 * geometricPsi 3 [0,0,5,4,2] + 1 / 90 *
      geometricPsi 3 [0,0,4,4,3] := by
  let T := topologicalPsiTheory
  obtain ⟨a,b,c,d,e,_⟩ := Sixteen.small_sides T
  norm_num [geometric_cut,show Finset.range 5 = {0, 1, 2, 3, 4} by decide,
    Finset.sum_powerset_insert,List.filter,
    show ({4} : Finset ℕ).powerset = {∅,{4}} by decide,
    selected,show List.range 5 = [0, 1, 2, 3, 4] by decide,
    factor,Cutting.psi_through_two T (g := 1) (by decide),
    Cutting.psi_through_two T (g := 2) (by decide),a,b,c,d,e]
  ring

set_option maxHeartbeats 3000000 in
-- Count assignments of labelled points before collecting equal exponents.
private theorem split_54333 :
    cut geometricPsi 5 [5,4,3,3,3] 1 = 1 / 8 * geometricPsi 4 [0,0,5,4,3,3] ∧
    cut geometricPsi 5 [5,4,3,3,3] 2 = 17 / 320 * geometricPsi 3 [0,0,5,3,3] := by
  let T := topologicalPsiTheory
  obtain ⟨a,b,c,d,e,_⟩ := Sixteen.small_sides T
  norm_num [geometric_cut,show Finset.range 5 = {0, 1, 2, 3, 4} by decide,
    Finset.sum_powerset_insert,List.filter,
    show ({4} : Finset ℕ).powerset = {∅,{4}} by decide,
    selected,show List.range 5 = [0, 1, 2, 3, 4] by decide,
    factor,Cutting.psi_through_two T (g := 1) (by decide),
    Cutting.psi_through_two T (g := 2) (by decide),a,b,c,d,e]
  constructor <;> ring

set_option maxHeartbeats 8500000 in
-- Count assignments of labelled points before collecting equal exponents.
private theorem split_433333 :
    cut geometricPsi 5 [4,3,3,3,3,3] 1 = 5 / 24 * geometricPsi 4 [0,0,4,3,3,3,3] ∧
    cut geometricPsi 5 [4,3,3,3,3,3] 2 = 17 / 192 * geometricPsi 3 [0,0,3,3,3,3] := by
  let T := topologicalPsiTheory
  obtain ⟨a,b,c,d,e,_⟩ := Sixteen.small_sides T
  norm_num [geometric_cut,show Finset.range 6 = {0, 1, 2, 3, 4, 5} by decide,
    Finset.sum_powerset_insert,List.filter,
    show ({5} : Finset ℕ).powerset = {∅,{5}} by decide,
    selected,show List.range 6 = [0, 1, 2, 3, 4, 5] by decide,
    factor,Cutting.psi_through_two T (g := 1) (by decide),
    Cutting.psi_through_two T (g := 2) (by decide),a,b,c,d,e]
  constructor <;> ring

private theorem split_763 :
    cut geometricPsi 5 [7,6,3] 1 = 1 / 24 * geometricPsi 4 [0,0,7,6] := by
  let T := topologicalPsiTheory
  have a := (Sixteen.small_sides T).1
  norm_num [geometric_cut,show Finset.range 3 = {0, 1, 2} by decide,
    Finset.sum_powerset_insert,List.filter,
    show ({2} : Finset ℕ).powerset = {∅,{2}} by decide,
    selected,show List.range 3 = [0, 1, 2] by decide,
    factor,Cutting.psi_through_two T (g := 1) (by decide),a]

theorem one_four_cuts :
    cut geometricPsi 5 [6,5,5] 1 = 0 ∧
    cut geometricPsi 5 [8,6,2] 1 = 0 ∧
    cut geometricPsi 5 [7,6,2,2] 1 = 1 / 6 * geometricPsi 4 [0,0,7,6] ∧
    cut geometricPsi 5 [6,5,4,2] 1 = 0 ∧
    cut geometricPsi 5 [5,4,4,4] 1 = 0 ∧
    cut geometricPsi 5 [7,5,2,2,2] 1 = 1 / 2 * geometricPsi 4 [0,0,7,5,2] ∧
    cut geometricPsi 5 [5,4,4,3,2] 1 = 1 / 24 * geometricPsi 4 [0,0,5,4,4,2] ∧
    cut geometricPsi 5 [5,4,3,3,3] 1 = 1 / 8 * geometricPsi 4 [0,0,5,4,3,3] ∧
    cut geometricPsi 5 [4,3,3,3,3,3] 1 = 5 / 24 * geometricPsi 4 [0,0,4,3,3,3,3] :=
  ⟨split_655, split_862, split_7622.1, split_6542.1, split_5444.1, split_75222.1, split_54432.1,
    split_54333.1, split_433333.1⟩

theorem two_three_cuts :
    cut geometricPsi 5 [6,5,5] 2 + 4 * cut geometricPsi 5 [7,6,3] 2 = 1123 / 278691840 ∧
    cut geometricPsi 5 [8,6,2] 2 = 11 / 39813120 ∧
    cut geometricPsi 5 [7,6,2,2] 2 - cut geometricPsi 5 [7,6,3] 2 = 7591 / 1114767360 ∧
    cut geometricPsi 5 [6,5,4,2] 2 + 219 / 5 * cut geometricPsi 5 [7,6,3] 2 = 374867 / 5573836800
      ∧
    cut geometricPsi 5 [5,4,4,4] 2 = 0 ∧
    cut geometricPsi 5 [7,5,2,2,2] 2 - 192 / 5 * cut geometricPsi 5 [7,6,3] 2 = 7591 / 29030400 ∧
    cut geometricPsi 5 [5,4,4,3,2] 2 + 7476 / 5 * cut geometricPsi 5 [7,6,3] 2 = 5971 / 2457600 ∧
    cut geometricPsi 5 [5,4,3,3,3] 2 - 3672 / 5 * cut geometricPsi 5 [7,6,3] 2 = 207961 /
      154828800 ∧
    cut geometricPsi 5 [4,3,3,3,3,3] 2 - 17136 * cut geometricPsi 5 [7,6,3] 2 = 55063 / 829440 :=
      by
  obtain ⟨a,b,c,d,e,f⟩ := cubic_sides
  refine ⟨Sixteen.measured_cuts,Sixteen.two_three_cuts.2.2.2.2.2.1,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [split_7622.2]
    linear_combination 1 / 1152 * a
  · rw [split_6542.2]
    linear_combination 1 / 90 * c + 1 / 1152 * b
  · exact split_5444.2
  · rw [split_75222.2]
    linear_combination 1 / 30 * a
  · rw [split_54432.2]
    linear_combination 17 / 480 * b + 1 / 90 * e
  · rw [split_54333.2]
    linear_combination 17 / 320 * d
  · rw [split_433333.2]
    linear_combination 17 / 192 * f

/-- Both types of separating cuts cancel up to this numerical constant.
The torus side uses the same labelled genus-four integral in the last two rows. -/
theorem separating_triplet :
    3 * (cut geometricPsi 5 [6,5,5] 1 + cut geometricPsi 5 [6,5,5] 2) +
    16 * (cut geometricPsi 5 [7,6,3] 1 + cut geometricPsi 5 [7,6,3] 2) -
    4 * (cut geometricPsi 5 [7,6,2,2] 1 + cut geometricPsi 5 [7,6,2,2] 2) =
      -(2111 / 139345920) := by
  rw [split_655,split_763,split_7622.1]
  obtain ⟨a,_,b,_⟩ := two_three_cuts
  linear_combination 3 * a - 4 * b

theorem residual_triplet :
    3 * residual [6,5,5] + 16 * residual [7,6,3] - 4 * residual [7,6,2,2] =
      36 * geometricPsi 5 [0,6,5,5] + 192 * geometricPsi 5 [0,7,6,3] -
      52 * geometricPsi 5 [0,7,6,2,2] - geometricPsi 4 [0,0,0,0,6,5,5] / 4 -
      4 / 3 * geometricPsi 4 [0,0,0,0,7,6,3] + geometricPsi 4 [0,0,0,0,7,6,2,2] / 3 +
      2111 / 139345920 := by
  norm_num [residual,Sixteen.five]
  linear_combination -separating_triplet

theorem no_separating_5444 :
    boundary geometricPsi 5 [5,4,4,4] = geometricPsi 4 [0,0,0,0,5,4,4,4] / 12 := by
  rw [Sixteen.five,split_5444.1,split_5444.2,add_zero,add_zero]

end Nine

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
