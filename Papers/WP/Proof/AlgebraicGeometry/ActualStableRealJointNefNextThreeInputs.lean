import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextThreePrimitives

/-! Exact genus-three values of the last five one-point coefficients and first mixed pairs. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem three_input_3 : q P 3 3 = 127189/82944 * ρ ^ 4 := by
  obtain ⟨_,_,h35,_,_,h234,h333,_,h2233,h22223,_⟩ := three_primitives P
  have v0 : P.psi 3 [3,2,2,2,2] = P.psi 3 [2,2,2,2,3] := P.symmetry 3 _ _ (by decide)
  have v1 : P.psi 3 [3,2,2,3] = P.psi 3 [2,2,3,3] := P.symmetry 3 _ _ (by decide)
  have v3 : P.psi 3 [3,2,4] = P.psi 3 [2,3,4] := P.symmetry 3 _ _ (by decide)
  let f : List ℤ → ℝ := fun l => P.psi 3 (3 :: l.tail)
  have h := OnePoint.weight_4 f
  norm_num [f,Nat.factorial,v0,v1,v3,h22223,h2233,h333,h234,h35] at h
  rw [q,normalized_kappa_zero P 3 [3] (by decide) (by decide)]
  change ρ ^ 4 * ((↑(oddFactorial 3) * 1) *
    OnePoint.weightedBackground f 4) = _
  norm_num [oddFactorial,Finset.prod_range_succ]
  linear_combination 105 * ρ ^ 4 / 24 * h

theorem three_input_4 : q P 3 4 = 47209/9216 * ρ ^ 3 := (genus_three_top P).1

theorem three_input_5 : q P 3 5 = 41591/3072 * ρ ^ 2 := (genus_three_top P).2

theorem three_input_6 : q P 3 6 = 77077/3072 * ρ ^ 1 := by
  obtain ⟨_,h26,_,_,_,_,_,_,_,_,_⟩ := three_primitives P
  have v0 : P.psi 3 [6,2] = P.psi 3 [2,6] := P.symmetry 3 _ _ (by decide)
  let f : List ℤ → ℝ := fun l => P.psi 3 (6 :: l.tail)
  have h := OnePoint.weight_1 f
  norm_num [f,Nat.factorial,v0,h26] at h
  rw [q,normalized_kappa_zero P 3 [6] (by decide) (by decide)]
  change ρ ^ 1 * ((↑(oddFactorial 6) * 1) *
    OnePoint.weightedBackground f 1) = _
  norm_num [oddFactorial,Finset.prod_range_succ]
  linear_combination 135135 * ρ ^ 1 / 1 * h

theorem three_input_7 : q P 3 7 = 25025/1024 := by
  obtain ⟨h7,_,_,_,_,_,_,_,_,_,_⟩ := three_primitives P
  let f : List ℤ → ℝ := fun l => P.psi 3 (7 :: l.tail)
  have h := OnePoint.weight_0 f
  norm_num [f,Nat.factorial,h7] at h
  rw [q,normalized_kappa_zero P 3 [7] (by decide) (by decide)]
  change ρ ^ 0 * ((↑(oddFactorial 7) * 1) *
    OnePoint.weightedBackground f 0) = _
  norm_num [oddFactorial,Finset.prod_range_succ]
  linear_combination 2027025 * ρ ^ 0 / 1 * h

theorem three_input_22 : normalized P 3 [2,2] 0 = 34885/768 * ρ ^ 4 := by
  obtain ⟨_,_,_,_,h225,_,_,h2224,h2233,h22223,h222222⟩ := three_primitives P
  let f : List ℤ → ℝ := fun l => P.psi 3 (2 :: 2 :: l.tail)
  have h := OnePoint.weight_4 f
  norm_num [f,Nat.factorial,h222222,h22223,h2233,h2224,h225] at h
  rw [normalized_kappa_zero P 3 [2,2] (by decide) (by decide)]
  change ρ ^ 4 * ((↑(oddFactorial 2) * (↑(oddFactorial 2) * 1)) *
    OnePoint.weightedBackground f 4) = _
  norm_num [oddFactorial,Finset.prod_range_succ]
  linear_combination 225 * ρ ^ 4 / 24 * h

theorem three_input_23 : normalized P 3 [2,3] 0 = 600955/4608 * ρ ^ 3 := by
  obtain ⟨_,_,_,_,_,h234,_,_,h2233,h22223,_⟩ := three_primitives P
  have v0 : P.psi 3 [2,3,2,2,2] = P.psi 3 [2,2,2,2,3] := P.symmetry 3 _ _ (by decide)
  have v1 : P.psi 3 [2,3,2,3] = P.psi 3 [2,2,3,3] := P.symmetry 3 _ _ (by decide)
  let f : List ℤ → ℝ := fun l => P.psi 3 (2 :: 3 :: l.tail)
  have h := OnePoint.weight_3 f
  norm_num [f,Nat.factorial,v0,v1,h22223,h2233,h234] at h
  rw [normalized_kappa_zero P 3 [2,3] (by decide) (by decide)]
  change ρ ^ 3 * ((↑(oddFactorial 2) * (↑(oddFactorial 3) * 1)) *
    OnePoint.weightedBackground f 3) = _
  norm_num [oddFactorial,Finset.prod_range_succ]
  linear_combination 1575 * ρ ^ 3 / 6 * h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
