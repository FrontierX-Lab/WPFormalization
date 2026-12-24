import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticNineBoundary

/-! Independent numerical genus-five moments eliminating the two short upper terms. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal
open WP.Analysis.DifferentialPolynomials

namespace Nine

set_option maxHeartbeats 2300000 in
-- Solve in the measured genus-five rows, omitting the other short test.
private theorem agreement_655 (P : PsiTheory) :
    15 * defect P 5 [0,6,5,5] + 90 * defect P 5 [0,7,5,4] + 120 * defect P 5 [0,7,6,3] + 10 *
      defect P 5 [0,8,4,4] + 90 * defect P 5 [0,8,5,3] + 490 * defect P 5 [0,9,4,3] + 90 * defect
      P 5 [0,9,5,2] + 108 * defect P 5 [0,9,6] + 560 * defect P 5 [0,10,3,3] - 160 * defect P 5
      [0,10,4,2] - 144 * defect P 5 [0,10,5] + 720 * defect P 5 [0,11,3,2] + 8548 * defect P 5
      [0,11,4] + 19820 * defect P 5 [0,12,2,2] = 0 := by
  obtain ⟨a0,a1,a2,a3,a4,_,a6,a7,a8,a9,a10,a11,a12,a13,a14,_⟩ := upper_rows P
  rw [a0,a1,a2,a3,a4,a6,a7,a8,a9,a10,a11,a12,a13,a14]
  linear_combination
    17 / 216 * row510 P + 1909 / 3024 * row530 P - 49 / 405 * row520 P - 12449 / 90720 * row511 P
      + 419 / 2268 * row521 P + 1027 / 9072 * row512 P

private theorem numerical_655 (P : PsiTheory) :
    15 * P.psi 5 [0,6,5,5] + 90 * P.psi 5 [0,7,5,4] + 120 * P.psi 5 [0,7,6,3] + 10 * P.psi 5
      [0,8,4,4] + 90 * P.psi 5 [0,8,5,3] + 490 * P.psi 5 [0,9,4,3] + 90 * P.psi 5 [0,9,5,2] + 108
      * P.psi 5 [0,9,6] + 560 * P.psi 5 [0,10,3,3] - 160 * P.psi 5 [0,10,4,2] - 144 * P.psi 5
      [0,10,5] + 720 * P.psi 5 [0,11,3,2] + 8548 * P.psi 5 [0,11,4] + 19820 * P.psi 5 [0,12,2,2]
      = 100076603 / 418037760 := by
  obtain ⟨b0,b1,b2,b3,b4,_,b6,b7,b8,b9,b10,b11,b12,b13,b14,_⟩ := Sixteen.readings P
  have h (L : List ℤ) (hL : ∀ x ∈ L, 2 ≤ x) :
      P.psi 5 (0 :: L) = boundary P.psi 5 L / (2 * (5 : ℝ) + L.length - 1) := by
    apply (eq_div_iff (by linarith : 2 * (5 : ℝ) + L.length - 1 ≠ 0)).mpr
    rw [mul_comm]
    exact numerical_boundary P 5 (by decide) L hL
  simp (disch := norm_num) only [h,b0,b1,b2,b3,b4,b6,b7,b8,b9,b10,b11,b12,b13,b14]
  norm_num

theorem upper_655 :
    15 * geometricPsi 5 [0,6,5,5] + 90 * geometricPsi 5 [0,7,5,4] + 120 * geometricPsi 5
      [0,7,6,3] + 10 * geometricPsi 5 [0,8,4,4] + 90 * geometricPsi 5 [0,8,5,3] + 490 *
      geometricPsi 5 [0,9,4,3] + 90 * geometricPsi 5 [0,9,5,2] + 108 * geometricPsi 5 [0,9,6] +
      560 * geometricPsi 5 [0,10,3,3] - 160 * geometricPsi 5 [0,10,4,2] - 144 * geometricPsi 5
      [0,10,5] + 720 * geometricPsi 5 [0,11,3,2] + 8548 * geometricPsi 5 [0,11,4] + 19820 *
      geometricPsi 5 [0,12,2,2] = 100076603 / 418037760 := by
  let T := topologicalPsiTheory
  have h := agreement_655 T
  unfold defect at h
  linear_combination h + numerical_655 T

theorem isolate_655 :
    residual [6,5,5] + 72 * geometricPsi 5 [0,7,5,4] + 96 * geometricPsi 5 [0,7,6,3] + 8 *
      geometricPsi 5 [0,8,4,4] + 72 * geometricPsi 5 [0,8,5,3] + 392 * geometricPsi 5 [0,9,4,3] +
      72 * geometricPsi 5 [0,9,5,2] + 432 / 5 * geometricPsi 5 [0,9,6] + 448 * geometricPsi 5
      [0,10,3,3] - 128 * geometricPsi 5 [0,10,4,2] - 576 / 5 * geometricPsi 5 [0,10,5] + 576 *
      geometricPsi 5 [0,11,3,2] + 34192 / 5 * geometricPsi 5 [0,11,4] + 15856 * geometricPsi 5
      [0,12,2,2] - 4 * boundary geometricPsi 5 [7,6,3] - 24 * boundary geometricPsi 5 [9,4,3] +
      12 * boundary geometricPsi 5 [9,5,2] + 9 * boundary geometricPsi 5 [9,6] + 14 * boundary
      geometricPsi 5 [10,3,3] - 161 * boundary geometricPsi 5 [10,5] - 32 * boundary geometricPsi
      5 [11,3,2] = 869234987 / 5573836800 := by
  norm_num [residual]
  linear_combination 4 / 5 * upper_655 - boundary_655

set_option maxHeartbeats 2300000 in
-- Solve in the measured genus-five rows, omitting the other short test.
private theorem agreement_862 (P : PsiTheory) :
    10 * defect P 5 [0,8,6,2] + 5 * defect P 5 [0,9,5,2] - 101 * defect P 5 [0,9,6] + 30 * defect
      P 5 [0,10,4,2] + 43 * defect P 5 [0,10,5] + 110 * defect P 5 [0,11,3,2] - 406 * defect P 5
      [0,11,4] - 440 * defect P 5 [0,12,2,2] = 0 := by
  obtain ⟨_,_,_,_,_,a5,_,a7,a8,_,a10,a11,a12,a13,a14,_⟩ := upper_rows P
  rw [a5,a7,a8,a10,a11,a12,a13,a14]
  linear_combination
    71 / 99792 * row510 P - 1 / 63 * row530 P + 16 / 2835 * row520 P + 221 / 181440 * row511 P -
      43 / 6048 * row521 P - 11 / 6048 * row512 P

private theorem numerical_862 (P : PsiTheory) :
    10 * P.psi 5 [0,8,6,2] + 5 * P.psi 5 [0,9,5,2] - 101 * P.psi 5 [0,9,6] + 30 * P.psi 5
      [0,10,4,2] + 43 * P.psi 5 [0,10,5] + 110 * P.psi 5 [0,11,3,2] - 406 * P.psi 5 [0,11,4] -
      440 * P.psi 5 [0,12,2,2] = 5450317 / 3344302080 := by
  obtain ⟨_,_,_,_,_,b5,_,b7,b8,_,b10,b11,b12,b13,b14,_⟩ := Sixteen.readings P
  have h (L : List ℤ) (hL : ∀ x ∈ L, 2 ≤ x) :
      P.psi 5 (0 :: L) = boundary P.psi 5 L / (2 * (5 : ℝ) + L.length - 1) := by
    apply (eq_div_iff (by linarith : 2 * (5 : ℝ) + L.length - 1 ≠ 0)).mpr
    rw [mul_comm]
    exact numerical_boundary P 5 (by decide) L hL
  simp (disch := norm_num) only [h,b5,b7,b8,b10,b11,b12,b13,b14]
  norm_num

theorem upper_862 :
    10 * geometricPsi 5 [0,8,6,2] + 5 * geometricPsi 5 [0,9,5,2] - 101 * geometricPsi 5 [0,9,6] +
      30 * geometricPsi 5 [0,10,4,2] + 43 * geometricPsi 5 [0,10,5] + 110 * geometricPsi 5
      [0,11,3,2] - 406 * geometricPsi 5 [0,11,4] - 440 * geometricPsi 5 [0,12,2,2] = 5450317 /
      3344302080 := by
  let T := topologicalPsiTheory
  have h := agreement_862 T
  unfold defect at h
  linear_combination h + numerical_862 T

theorem isolate_862 :
    residual [8,6,2] + 6 * geometricPsi 5 [0,9,5,2] - 606 / 5 * geometricPsi 5 [0,9,6] + 36 *
      geometricPsi 5 [0,10,4,2] + 258 / 5 * geometricPsi 5 [0,10,5] + 132 * geometricPsi 5
      [0,11,3,2] - 2436 / 5 * geometricPsi 5 [0,11,4] - 528 * geometricPsi 5 [0,12,2,2] + 4 *
      boundary geometricPsi 5 [9,5,2] - 9 * boundary geometricPsi 5 [10,4,2] + 16 * boundary
      geometricPsi 5 [11,3,2] - 25 * boundary geometricPsi 5 [12,2,2] = 4763057 / 2786918400 :=
      by
  norm_num [residual]
  linear_combination 6 / 5 * upper_862 - boundary_862

end Nine

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
