import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticCoeff45
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticCoeff55

/-! Interpolation at rational slopes of the degree-5 part of the measured kernel. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Universal Polynomial

private theorem interp5 {b c d e f g : ℝ}
    (p : ∀ a : ℝ, b + a*c + a^2*d + a^3*e + a^4*f + a^5*g = 0) :
    b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination 1 * p 0
  · linear_combination -1 / 3 * p 0 + 1 * p 1 - 1 / 2 * p (-1) - 1 / 4 * p 2 +
      1 / 20 * p (-2) + 1 / 30 * p 3
  · linear_combination -5 / 4 * p 0 + 2 / 3 * p 1 + 2 / 3 * p (-1) - 1 / 24 * p 2 -
      1 / 24 * p (-2)
  · linear_combination 5 / 12 * p 0 - 7 / 12 * p 1 - 1 / 24 * p (-1) + 7 / 24 * p 2 -
      1 / 24 * p (-2) - 1 / 24 * p 3
  · linear_combination 1 / 4 * p 0 - 1 / 6 * p 1 - 1 / 6 * p (-1) + 1 / 24 * p 2 +
      1 / 24 * p (-2)

theorem row441 (P : PsiTheory) :
    1 * defect P 4 [10] - 1 * defect P 4 [9,2] - 1 * defect P 4 [8,3] - 1 * defect P 4 [7,4] +
    1 * defect P 4 [7,3,2] - 1 * defect P 4 [6,5] + 1 / 2 * defect P 4 [6,3,3] +
    1 / 2 * defect P 4 [5,5,2] + 1 * defect P 4 [5,4,3] - 1 / 2 * defect P 4 [5,3,3,2] -
    1 / 6 * defect P 4 [4,3,3,3] + 1 / 24 * defect P 4 [3,3,3,3,2] = 0 :=
  (interp5 (eq45 P)).2.1

theorem row432 (P : PsiTheory) :
    16 * defect P 4 [9,2] + 1 * defect P 4 [8,3] - 6 * defect P 4 [8,2,2] +
    9 * defect P 4 [7,4] - 10 * defect P 4 [7,3,2] + 4 * defect P 4 [6,5] -
    8 * defect P 4 [6,4,2] - 1 * defect P 4 [6,3,3] + 3 * defect P 4 [6,3,2,2] -
    4 * defect P 4 [5,5,2] - 5 * defect P 4 [5,4,3] + 1 * defect P 4 [5,4,2,2] +
    3 * defect P 4 [5,3,3,2] - 1 * defect P 4 [4,4,4] + 2 * defect P 4 [4,4,3,2] +
    1 / 2 * defect P 4 [4,3,3,3] - 1 / 2 * defect P 4 [4,3,3,2,2] -
    1 / 6 * defect P 4 [3,3,3,3,2] = 0 :=
  (interp5 (eq45 P)).2.2.1

theorem row423 (P : PsiTheory) :
    36 * defect P 4 [8,2,2] + 9 * defect P 4 [7,3,2] - 6 * defect P 4 [7,2,2,2] +
    20 * defect P 4 [6,4,2] + 1 / 2 * defect P 4 [6,3,3] - 12 * defect P 4 [6,3,2,2] +
    8 * defect P 4 [5,5,2] + 4 * defect P 4 [5,4,3] - 8 * defect P 4 [5,4,2,2] -
    9 / 2 * defect P 4 [5,3,3,2] + 1 * defect P 4 [5,3,2,2,2] + 1 * defect P 4 [4,4,4] -
    4 * defect P 4 [4,4,3,2] + 1 / 3 * defect P 4 [4,4,2,2,2] - 1 / 2 * defect P 4 [4,3,3,3] +
    3 / 2 * defect P 4 [4,3,3,2,2] + 1 / 4 * defect P 4 [3,3,3,3,2] = 0 :=
  (interp5 (eq45 P)).2.2.2.1

theorem row414 (P : PsiTheory) :
    16 * defect P 4 [7,2,2,2] + 9 * defect P 4 [6,3,2,2] - 1 * defect P 4 [6,2,2,2,2] +
    7 * defect P 4 [5,4,2,2] + 2 * defect P 4 [5,3,3,2] - 2 * defect P 4 [5,3,2,2,2] +
    2 * defect P 4 [4,4,3,2] - 2 / 3 * defect P 4 [4,4,2,2,2] + 1 / 6 * defect P 4 [4,3,3,3] -
    3 / 2 * defect P 4 [4,3,3,2,2] - 1 / 6 * defect P 4 [3,3,3,3,2] = 0 :=
  (interp5 (eq45 P)).2.2.2.2

theorem row550 (P : PsiTheory) :
    630 * defect P 5 [13] - 300 * defect P 5 [11,3] - 40 * defect P 5 [10,4] -
    126 * defect P 5 [9,5] + 60 * defect P 5 [9,3,3] - 72 * defect P 5 [8,6] +
    24 * defect P 5 [8,4,3] - 36 * defect P 5 [7,7] + 42 * defect P 5 [7,5,3] +
    2 * defect P 5 [7,4,4] - 6 * defect P 5 [7,3,3,3] + 18 * defect P 5 [6,6,3] +
    12 * defect P 5 [6,5,4] - 6 * defect P 5 [6,4,3,3] + 3 * defect P 5 [5,5,5] -
    3 * defect P 5 [5,5,3,3] - 2 * defect P 5 [5,4,4,3] + 1 / 4 * defect P 5 [5,3,3,3,3] +
    1 / 3 * defect P 5 [4,4,3,3,3] = 0 :=
  (interp5 (eq55 P)).1

theorem row541 (P : PsiTheory) :
    -7350 * defect P 5 [13] + 4200 * defect P 5 [12,2] + 2700 * defect P 5 [11,3] +
    1640 * defect P 5 [10,4] - 1200 * defect P 5 [10,3,2] + 1182 * defect P 5 [9,5] -
    240 * defect P 5 [9,4,2] - 420 * defect P 5 [9,3,3] + 912 * defect P 5 [8,6] -
    312 * defect P 5 [8,5,2] - 432 * defect P 5 [8,4,3] + 120 * defect P 5 [8,3,3,2] +
    420 * defect P 5 [7,7] - 240 * defect P 5 [7,6,2] - 342 * defect P 5 [7,5,3] -
    94 * defect P 5 [7,4,4] + 72 * defect P 5 [7,4,3,2] + 34 * defect P 5 [7,3,3,3] -
    150 * defect P 5 [6,6,3] - 168 * defect P 5 [6,5,4] + 60 * defect P 5 [6,5,3,2] +
    12 * defect P 5 [6,4,4,2] + 48 * defect P 5 [6,4,3,3] - 4 * defect P 5 [6,3,3,3,2] -
    27 * defect P 5 [5,5,5] + 12 * defect P 5 [5,5,4,2] + 21 * defect P 5 [5,5,3,3] +
    26 * defect P 5 [5,4,4,3] - 6 * defect P 5 [5,4,3,3,2] - 5 / 4 * defect P 5 [5,3,3,3,3] +
    4 / 3 * defect P 5 [4,4,4,4] - 4 / 3 * defect P 5 [4,4,4,3,2] -
    5 / 3 * defect P 5 [4,4,3,3,3] = 0 :=
  (interp5 (eq55 P)).2.1

theorem row532 (P : PsiTheory) :
    -29400 * defect P 5 [12,2] - 2400 * defect P 5 [11,3] + 6300 * defect P 5 [11,2,2] -
    5800 * defect P 5 [10,4] + 6600 * defect P 5 [10,3,2] - 2496 * defect P 5 [9,5] +
    3240 * defect P 5 [9,4,2] + 660 * defect P 5 [9,3,3] - 900 * defect P 5 [9,3,2,2] -
    1920 * defect P 5 [8,6] + 2064 * defect P 5 [8,5,2] + 1152 * defect P 5 [8,4,3] -
    240 * defect P 5 [8,4,2,2] - 540 * defect P 5 [8,3,3,2] - 864 * defect P 5 [7,7] +
    1584 * defect P 5 [7,6,2] + 738 * defect P 5 [7,5,3] - 168 * defect P 5 [7,5,2,2] +
    362 * defect P 5 [7,4,4] - 456 * defect P 5 [7,4,3,2] - 66 * defect P 5 [7,3,3,3] +
    30 * defect P 5 [7,3,3,2,2] + 318 * defect P 5 [6,6,3] - 72 * defect P 5 [6,6,2,2] +
    516 * defect P 5 [6,5,4] - 324 * defect P 5 [6,5,3,2] - 108 * defect P 5 [6,4,4,2] -
    108 * defect P 5 [6,4,3,3] + 24 * defect P 5 [6,4,3,2,2] + 16 * defect P 5 [6,3,3,3,2] +
    72 * defect P 5 [5,5,5] - 90 * defect P 5 [5,5,4,2] - 45 * defect P 5 [5,5,3,3] +
    9 * defect P 5 [5,5,3,2,2] - 66 * defect P 5 [5,4,4,3] + 6 * defect P 5 [5,4,4,2,2] +
    24 * defect P 5 [5,4,3,3,2] + 5 / 2 * defect P 5 [5,3,3,3,3] - 4 * defect P 5 [4,4,4,4] +
    16 / 3 * defect P 5 [4,4,4,3,2] + 10 / 3 * defect P 5 [4,4,3,3,3] = 0 :=
  (interp5 (eq55 P)).2.2.1

theorem row523 (P : PsiTheory) :
    -26460 * defect P 5 [11,2,2] - 5400 * defect P 5 [10,3,2] + 2520 * defect P 5 [10,2,2,2] -
    5520 * defect P 5 [9,4,2] - 300 * defect P 5 [9,3,3] + 3060 * defect P 5 [9,3,2,2] -
    2832 * defect P 5 [8,5,2] - 744 * defect P 5 [8,4,3] + 1200 * defect P 5 [8,4,2,2] +
    720 * defect P 5 [8,3,3,2] - 120 * defect P 5 [8,3,2,2,2] - 2064 * defect P 5 [7,6,2] -
    438 * defect P 5 [7,5,3] + 696 * defect P 5 [7,5,2,2] - 270 * defect P 5 [7,4,4] +
    696 * defect P 5 [7,4,3,2] - 40 * defect P 5 [7,4,2,2,2] + 54 * defect P 5 [7,3,3,3] -
    90 * defect P 5 [7,3,3,2,2] - 186 * defect P 5 [6,6,3] + 288 * defect P 5 [6,6,2,2] -
    360 * defect P 5 [6,5,4] + 468 * defect P 5 [6,5,3,2] - 24 * defect P 5 [6,5,2,2,2] +
    180 * defect P 5 [6,4,4,2] + 96 * defect P 5 [6,4,3,3] - 72 * defect P 5 [6,4,3,2,2] -
    24 * defect P 5 [6,3,3,3,2] - 48 * defect P 5 [5,5,5] + 144 * defect P 5 [5,5,4,2] +
    39 * defect P 5 [5,5,3,3] - 27 * defect P 5 [5,5,3,2,2] + 62 * defect P 5 [5,4,4,3] -
    18 * defect P 5 [5,4,4,2,2] - 36 * defect P 5 [5,4,3,3,2] - 5 / 2 * defect P 5 [5,3,3,3,3] +
    4 * defect P 5 [4,4,4,4] - 8 * defect P 5 [4,4,4,3,2] - 10 / 3 * defect P 5 [4,4,3,3,3] = 0 :=
  (interp5 (eq55 P)).2.2.2.1

theorem row514 (P : PsiTheory) :
    -5880 * defect P 5 [10,2,2,2] - 2160 * defect P 5 [9,3,2,2] +
    210 * defect P 5 [9,2,2,2,2] - 960 * defect P 5 [8,4,2,2] - 300 * defect P 5 [8,3,3,2] +
    240 * defect P 5 [8,3,2,2,2] - 528 * defect P 5 [7,5,2,2] - 312 * defect P 5 [7,4,3,2] +
    80 * defect P 5 [7,4,2,2,2] - 16 * defect P 5 [7,3,3,3] + 90 * defect P 5 [7,3,3,2,2] -
    216 * defect P 5 [6,6,2,2] - 204 * defect P 5 [6,5,3,2] + 48 * defect P 5 [6,5,2,2,2] -
    84 * defect P 5 [6,4,4,2] - 30 * defect P 5 [6,4,3,3] + 72 * defect P 5 [6,4,3,2,2] +
    16 * defect P 5 [6,3,3,3,2] - 66 * defect P 5 [5,5,4,2] - 12 * defect P 5 [5,5,3,3] +
    27 * defect P 5 [5,5,3,2,2] - 20 * defect P 5 [5,4,4,3] + 18 * defect P 5 [5,4,4,2,2] +
    24 * defect P 5 [5,4,3,3,2] + 5 / 4 * defect P 5 [5,3,3,3,3] -
    4 / 3 * defect P 5 [4,4,4,4] + 16 / 3 * defect P 5 [4,4,4,3,2] +
    5 / 3 * defect P 5 [4,4,3,3,3] = 0 :=
  (interp5 (eq55 P)).2.2.2.2

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
