import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticLongFour
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticLongFive

/-! Interpolation of the four mixed coefficients in degree four. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Universal Polynomial

private theorem identify {v w x y z : ℝ}
    (h : ∀ a : ℝ, v + a*w + a^2*x + a^3*y + a^4*z = 0) :
    v = 0 ∧ w = 0 ∧ x = 0 ∧ y = 0 := by
  refine ⟨by simpa using h 0,?_,?_,?_⟩
  · linear_combination 2 / 3 * (h 1 - h (-1)) - 1 / 12 * (h 2 - h (-2))
  · linear_combination (16 * (h 1 + h (-1)) - h 2 - h (-2) - 30 * h 0) / 24
  linear_combination (h 2 - h (-2) - 2 * (h 1 - h (-1))) / 12

theorem row440 (P : PsiTheory) :
    20 * defect P 4 [10] - 12 * defect P 4 [8,3] - 2 * defect P 4 [7,4] -
    6 * defect P 4 [6,5] + 3 * defect P 4 [6,3,3] + 2 * defect P 4 [5,4,3] -
    1 / 3 * defect P 4 [4,3,3,3] = 0 :=
  (identify (eq44 P)).1

theorem row431 (P : PsiTheory) :
    -200 * defect P 4 [10] + 120 * defect P 4 [9,2] + 84 * defect P 4 [8,3] +
    56 * defect P 4 [7,4] - 36 * defect P 4 [7,3,2] + 48 * defect P 4 [6,5] -
    12 * defect P 4 [6,4,2] - 15 * defect P 4 [6,3,3] - 6 * defect P 4 [5,5,2] -
    18 * defect P 4 [5,4,3] + 3 * defect P 4 [5,3,3,2] - 2 * defect P 4 [4,4,4] +
    2 * defect P 4 [4,4,3,2] + 4 / 3 * defect P 4 [4,3,3,3] = 0 :=
  (identify (eq44 P)).2.1

theorem row422 (P : PsiTheory) :
    -600 * defect P 4 [9,2] - 72 * defect P 4 [8,3] + 120 * defect P 4 [8,2,2] -
    114 * defect P 4 [7,4] + 132 * defect P 4 [7,3,2] - 78 * defect P 4 [6,5] +
    72 * defect P 4 [6,4,2] + 21 * defect P 4 [6,3,3] - 12 * defect P 4 [6,3,2,2] +
    30 * defect P 4 [5,5,2] + 30 * defect P 4 [5,4,3] - 6 * defect P 4 [5,4,2,2] -
    9 * defect P 4 [5,3,3,2] + 4 * defect P 4 [4,4,4] - 6 * defect P 4 [4,4,3,2] -
    2 * defect P 4 [4,3,3,3] = 0 :=
  (identify (eq44 P)).2.2.1

theorem row413 (P : PsiTheory) :
    -300 * defect P 4 [8,2,2] - 96 * defect P 4 [7,3,2] + 20 * defect P 4 [7,2,2,2] -
    60 * defect P 4 [6,4,2] - 9 * defect P 4 [6,3,3] + 24 * defect P 4 [6,3,2,2] -
    24 * defect P 4 [5,5,2] - 14 * defect P 4 [5,4,3] + 12 * defect P 4 [5,4,2,2] +
    9 * defect P 4 [5,3,3,2] - 2 * defect P 4 [4,4,4] + 6 * defect P 4 [4,4,3,2] +
    4 / 3 * defect P 4 [4,3,3,3] = 0 :=
  (identify (eq44 P)).2.2.2

theorem row540 (P : PsiTheory) :
    -58800 * defect P 5 [13] + 12600 * defect P 5 [11,3] + 2400 * defect P 5 [10,4] +
    2520 * defect P 5 [9,5] - 900 * defect P 5 [9,3,3] + 1728 * defect P 5 [8,6] -
    480 * defect P 5 [8,4,3] + 768 * defect P 5 [7,7] - 336 * defect P 5 [7,5,3] -
    72 * defect P 5 [7,4,4] + 20 * defect P 5 [7,3,3,3] - 144 * defect P 5 [6,6,3] -
    120 * defect P 5 [6,5,4] + 24 * defect P 5 [6,4,3,3] - 18 * defect P 5 [5,5,5] +
    9 * defect P 5 [5,5,3,3] + 12 * defect P 5 [5,4,4,3] + 2 / 3 * defect P 5 [4,4,4,4] = 0 :=
  (identify (eq54 P)).1

theorem row531 (P : PsiTheory) :
    376320 * defect P 5 [13] - 141120 * defect P 5 [12,2] - 65520 * defect P 5 [11,3] -
    28320 * defect P 5 [10,4] + 15120 * defect P 5 [10,3,2] - 15840 * defect P 5 [9,5] +
    3600 * defect P 5 [9,4,2] + 3960 * defect P 5 [9,3,3] - 10656 * defect P 5 [8,6] +
    2160 * defect P 5 [8,5,2] + 2880 * defect P 5 [8,4,3] - 360 * defect P 5 [8,3,3,2] -
    4656 * defect P 5 [7,7] + 1584 * defect P 5 [7,6,2] + 1728 * defect P 5 [7,5,3] +
    576 * defect P 5 [7,4,4] - 240 * defect P 5 [7,4,3,2] - 80 * defect P 5 [7,3,3,3] +
    720 * defect P 5 [6,6,3] + 792 * defect P 5 [6,5,4] - 144 * defect P 5 [6,5,3,2] -
    48 * defect P 5 [6,4,4,2] - 96 * defect P 5 [6,4,3,3] + 108 * defect P 5 [5,5,5] -
    36 * defect P 5 [5,5,4,2] - 36 * defect P 5 [5,5,3,3] - 48 * defect P 5 [5,4,4,3] -
    8 / 3 * defect P 5 [4,4,4,4] = 0 :=
  (identify (eq54 P)).2.1

theorem row522 (P : PsiTheory) :
    564480 * defect P 5 [12,2] + 52920 * defect P 5 [11,3] - 70560 * defect P 5 [11,2,2] +
    46080 * defect P 5 [10,4] - 50400 * defect P 5 [10,3,2] + 20880 * defect P 5 [9,5] -
    17280 * defect P 5 [9,4,2] - 5220 * defect P 5 [9,3,3] + 2520 * defect P 5 [9,3,2,2] +
    13248 * defect P 5 [8,6] - 8640 * defect P 5 [8,5,2] - 4320 * defect P 5 [8,4,3] +
    720 * defect P 5 [8,4,2,2] + 1080 * defect P 5 [8,3,3,2] + 5688 * defect P 5 [7,7] -
    6048 * defect P 5 [7,6,2] - 2448 * defect P 5 [7,5,3] + 360 * defect P 5 [7,5,2,2] -
    936 * defect P 5 [7,4,4] + 720 * defect P 5 [7,4,3,2] + 120 * defect P 5 [7,3,3,3] -
    1008 * defect P 5 [6,6,3] + 144 * defect P 5 [6,6,2,2] - 1224 * defect P 5 [6,5,4] +
    432 * defect P 5 [6,5,3,2] + 144 * defect P 5 [6,4,4,2] + 144 * defect P 5 [6,4,3,3] -
    162 * defect P 5 [5,5,5] + 108 * defect P 5 [5,5,4,2] + 54 * defect P 5 [5,5,3,3] +
    72 * defect P 5 [5,4,4,3] + 4 * defect P 5 [4,4,4,4] = 0 :=
  (identify (eq54 P)).2.2.1

theorem row513 (P : PsiTheory) :
    161280 * defect P 5 [11,2,2] + 35280 * defect P 5 [10,3,2] -
    6720 * defect P 5 [10,2,2,2] + 13680 * defect P 5 [9,4,2] + 2160 * defect P 5 [9,3,3] -
    5040 * defect P 5 [9,3,2,2] + 6480 * defect P 5 [8,5,2] + 1920 * defect P 5 [8,4,3] -
    1440 * defect P 5 [8,4,2,2] - 1080 * defect P 5 [8,3,3,2] + 4464 * defect P 5 [7,6,2] +
    1056 * defect P 5 [7,5,3] - 720 * defect P 5 [7,5,2,2] + 432 * defect P 5 [7,4,4] -
    720 * defect P 5 [7,4,3,2] - 80 * defect P 5 [7,3,3,3] + 432 * defect P 5 [6,6,3] -
    288 * defect P 5 [6,6,2,2] + 552 * defect P 5 [6,5,4] - 432 * defect P 5 [6,5,3,2] -
    144 * defect P 5 [6,4,4,2] - 96 * defect P 5 [6,4,3,3] + 72 * defect P 5 [5,5,5] -
    108 * defect P 5 [5,5,4,2] - 36 * defect P 5 [5,5,3,3] - 48 * defect P 5 [5,4,4,3] -
    8 / 3 * defect P 5 [4,4,4,4] = 0 :=
  (identify (eq54 P)).2.2.2

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
