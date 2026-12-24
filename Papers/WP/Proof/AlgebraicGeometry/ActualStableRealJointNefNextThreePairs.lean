import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextThreeInputs

/-! Remaining mixed entries of the genus-three row. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem three_input_24 : normalized P 3 [2,4] 0 = 150135/512 * ρ ^ 2 := by
  obtain ⟨_,_,_,_,_,h234,_,h2224,_,_,_⟩ := three_primitives P
  have v0 : P.psi 3 [2,4,2,2] = P.psi 3 [2,2,2,4] := P.symmetry 3 _ _ (by decide)
  have v1 : P.psi 3 [2,4,3] = P.psi 3 [2,3,4] := P.symmetry 3 _ _ (by decide)
  let f : List ℤ → ℝ := fun l => P.psi 3 (2 :: 4 :: l.tail)
  have h := OnePoint.weight_2 f
  norm_num [f,Nat.factorial,v0,v1,h2224,h234] at h
  rw [normalized_kappa_zero P 3 [2,4] (by decide) (by decide)]
  change ρ ^ 2 * ((↑(oddFactorial 2) * (↑(oddFactorial 4) * 1)) *
    OnePoint.weightedBackground f 2) = _
  norm_num [oddFactorial,Finset.prod_range_succ]
  linear_combination 14175 * ρ ^ 2 / 2 * h

theorem three_input_25 : normalized P 3 [2,5] 0 = 58905/128 * ρ ^ 1 := by
  obtain ⟨_,_,_,_,h225,_,_,_,_,_,_⟩ := three_primitives P
  have v0 : P.psi 3 [2,5,2] = P.psi 3 [2,2,5] := P.symmetry 3 _ _ (by decide)
  let f : List ℤ → ℝ := fun l => P.psi 3 (2 :: 5 :: l.tail)
  have h := OnePoint.weight_1 f
  norm_num [f,Nat.factorial,v0,h225] at h
  rw [normalized_kappa_zero P 3 [2,5] (by decide) (by decide)]
  change ρ ^ 1 * ((↑(oddFactorial 2) * (↑(oddFactorial 5) * 1)) *
    OnePoint.weightedBackground f 1) = _
  norm_num [oddFactorial,Finset.prod_range_succ]
  linear_combination 155925 * ρ ^ 1 / 1 * h

theorem three_input_26 : normalized P 3 [2,6] 0 = 385385/1024 := by
  obtain ⟨_,h26,_,_,_,_,_,_,_,_,_⟩ := three_primitives P
  let f : List ℤ → ℝ := fun l => P.psi 3 (2 :: 6 :: l.tail)
  have h := OnePoint.weight_0 f
  norm_num [f,Nat.factorial,h26] at h
  rw [normalized_kappa_zero P 3 [2,6] (by decide) (by decide)]
  change ρ ^ 0 * ((↑(oddFactorial 2) * (↑(oddFactorial 6) * 1)) *
    OnePoint.weightedBackground f 0) = _
  norm_num [oddFactorial,Finset.prod_range_succ]
  linear_combination 2027025 * ρ ^ 0 / 1 * h

theorem three_input_33 : normalized P 3 [3,3] 0 = 300825/1024 * ρ ^ 2 := by
  obtain ⟨_,_,_,_,_,_,h333,_,h2233,_,_⟩ := three_primitives P
  have v0 : P.psi 3 [3,3,2,2] = P.psi 3 [2,2,3,3] := P.symmetry 3 _ _ (by decide)
  let f : List ℤ → ℝ := fun l => P.psi 3 (3 :: 3 :: l.tail)
  have h := OnePoint.weight_2 f
  norm_num [f,Nat.factorial,v0,h2233,h333] at h
  rw [normalized_kappa_zero P 3 [3,3] (by decide) (by decide)]
  change ρ ^ 2 * ((↑(oddFactorial 3) * (↑(oddFactorial 3) * 1)) *
    OnePoint.weightedBackground f 2) = _
  norm_num [oddFactorial,Finset.prod_range_succ]
  linear_combination 11025 * ρ ^ 2 / 2 * h

theorem three_input_34 : normalized P 3 [3,4] 0 = 117705/256 * ρ ^ 1 := by
  obtain ⟨_,_,_,_,_,h234,_,_,_,_,_⟩ := three_primitives P
  have v0 : P.psi 3 [3,4,2] = P.psi 3 [2,3,4] := P.symmetry 3 _ _ (by decide)
  let f : List ℤ → ℝ := fun l => P.psi 3 (3 :: 4 :: l.tail)
  have h := OnePoint.weight_1 f
  norm_num [f,Nat.factorial,v0,h234] at h
  rw [normalized_kappa_zero P 3 [3,4] (by decide) (by decide)]
  change ρ ^ 1 * ((↑(oddFactorial 3) * (↑(oddFactorial 4) * 1)) *
    OnePoint.weightedBackground f 1) = _
  norm_num [oddFactorial,Finset.prod_range_succ]
  linear_combination 99225 * ρ ^ 1 / 1 * h

theorem three_input_35 : normalized P 3 [3,5] 0 = 193655/512 := by
  obtain ⟨_,_,h35,_,_,_,_,_,_,_,_⟩ := three_primitives P
  let f : List ℤ → ℝ := fun l => P.psi 3 (3 :: 5 :: l.tail)
  have h := OnePoint.weight_0 f
  norm_num [f,Nat.factorial,h35] at h
  rw [normalized_kappa_zero P 3 [3,5] (by decide) (by decide)]
  change ρ ^ 0 * ((↑(oddFactorial 3) * (↑(oddFactorial 5) * 1)) *
    OnePoint.weightedBackground f 0) = _
  norm_num [oddFactorial,Finset.prod_range_succ]
  linear_combination 1091475 * ρ ^ 0 / 1 * h

theorem three_input_44 : normalized P 3 [4,4] 0 = 191205/512 := by
  obtain ⟨_,_,_,h44,_,_,_,_,_,_,_⟩ := three_primitives P
  let f : List ℤ → ℝ := fun l => P.psi 3 (4 :: 4 :: l.tail)
  have h := OnePoint.weight_0 f
  norm_num [f,Nat.factorial,h44] at h
  rw [normalized_kappa_zero P 3 [4,4] (by decide) (by decide)]
  change ρ ^ 0 * ((↑(oddFactorial 4) * (↑(oddFactorial 4) * 1)) *
    OnePoint.weightedBackground f 0) = _
  norm_num [oddFactorial,Finset.prod_range_succ]
  linear_combination 893025 * ρ ^ 0 / 1 * h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
