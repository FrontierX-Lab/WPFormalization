import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticCoeff46
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticCoeff56

/-! Interpolation at rational slopes of the degree-6 part of the measured kernel. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Universal Polynomial

private theorem interp6 {b c d e f g h : ℝ}
    (p : ∀ a : ℝ, b + a*c + a^2*d + a^3*e + a^4*f + a^5*g + a^6*h = 0) :
    b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linear_combination 1 * p 0
  · linear_combination 3 / 4 * p 1 - 3 / 4 * p (-1) - 3 / 20 * p 2 + 3 / 20 * p (-2) +
      1 / 60 * p 3 - 1 / 60 * p (-3)
  · linear_combination -49 / 36 * p 0 + 3 / 4 * p 1 + 3 / 4 * p (-1) - 3 / 40 * p 2 -
      3 / 40 * p (-2) + 1 / 180 * p 3 + 1 / 180 * p (-3)
  · linear_combination -13 / 48 * p 1 + 13 / 48 * p (-1) + 1 / 6 * p 2 - 1 / 6 * p (-2) -
      1 / 48 * p 3 + 1 / 48 * p (-3)
  · linear_combination 7 / 18 * p 0 - 13 / 48 * p 1 - 13 / 48 * p (-1) + 1 / 12 * p 2 +
      1 / 12 * p (-2) - 1 / 144 * p 3 - 1 / 144 * p (-3)
  · linear_combination 1 / 48 * p 1 - 1 / 48 * p (-1) - 1 / 60 * p 2 + 1 / 60 * p (-2) +
      1 / 240 * p 3 - 1 / 240 * p (-3)

theorem row433 (P : PsiTheory) :
    -1 / 2 * defect P 4 [8,2,2] + 1 / 6 * defect P 4 [7,2,2,2] - 1 * defect P 4 [6,4,2] +
    1 / 2 * defect P 4 [6,3,2,2] + 1 / 2 * defect P 4 [5,4,2,2] -
    1 / 6 * defect P 4 [5,3,2,2,2] - 1 / 6 * defect P 4 [4,4,4] + 1 / 2 * defect P 4 [4,4,3,2] -
    1 / 4 * defect P 4 [4,3,3,2,2] + 1 / 36 * defect P 4 [3,3,3,2,2,2] = 0 :=
  (interp6 (eq46 P)).2.2.2.1

theorem row424 (P : PsiTheory) :
    -3 / 2 * defect P 4 [7,2,2,2] - 1 / 2 * defect P 4 [6,3,2,2] +
    1 / 4 * defect P 4 [6,2,2,2,2] - 2 * defect P 4 [5,4,2,2] + 5 / 6 * defect P 4 [5,3,2,2,2] -
    1 / 2 * defect P 4 [4,4,3,2] + 1 / 3 * defect P 4 [4,4,2,2,2] +
    1 / 2 * defect P 4 [4,3,3,2,2] - 1 / 12 * defect P 4 [4,3,2,2,2,2] -
    1 / 12 * defect P 4 [3,3,3,2,2,2] = 0 :=
  (interp6 (eq46 P)).2.2.2.2.1

theorem row415 (P : PsiTheory) :
    -3 / 4 * defect P 4 [6,2,2,2,2] - 2 / 3 * defect P 4 [5,3,2,2,2] +
    1 / 20 * defect P 4 [5,2,2,2,2,2] - 1 / 3 * defect P 4 [4,4,2,2,2] -
    1 / 4 * defect P 4 [4,3,3,2,2] + 1 / 6 * defect P 4 [4,3,2,2,2,2] +
    1 / 12 * defect P 4 [3,3,3,2,2,2] = 0 :=
  (interp6 (eq46 P)).2.2.2.2.2

theorem row560 (P : PsiTheory) :
    -1 * defect P 5 [13] + 1 * defect P 5 [11,3] + 1 * defect P 5 [9,5] -
    1 / 2 * defect P 5 [9,3,3] + 1 / 2 * defect P 5 [7,7] - 1 * defect P 5 [7,5,3] +
    1 / 6 * defect P 5 [7,3,3,3] - 1 / 6 * defect P 5 [5,5,5] + 1 / 4 * defect P 5 [5,5,3,3] -
    1 / 24 * defect P 5 [5,3,3,3,3] + 1 / 720 * defect P 5 [3,3,3,3,3,3] = 0 :=
  (interp6 (eq56 P)).1

theorem row551 (P : PsiTheory) :
    36 * defect P 5 [13] - 30 * defect P 5 [12,2] - 26 * defect P 5 [11,3] -
    22 * defect P 5 [10,4] + 20 * defect P 5 [10,3,2] - 20 * defect P 5 [9,5] +
    2 * defect P 5 [9,4,2] + 9 * defect P 5 [9,3,3] - 18 * defect P 5 [8,6] +
    12 * defect P 5 [8,5,2] + 14 * defect P 5 [8,4,3] - 6 * defect P 5 [8,3,3,2] -
    9 * defect P 5 [7,7] + 6 * defect P 5 [7,6,2] + 14 * defect P 5 [7,5,3] +
    2 * defect P 5 [7,4,4] - 2 * defect P 5 [7,4,3,2] - 2 * defect P 5 [7,3,3,3] +
    6 * defect P 5 [6,6,3] + 8 * defect P 5 [6,5,4] - 6 * defect P 5 [6,5,3,2] -
    4 * defect P 5 [6,4,3,3] + 1 * defect P 5 [6,3,3,3,2] + 2 * defect P 5 [5,5,5] -
    1 * defect P 5 [5,5,4,2] - 5 / 2 * defect P 5 [5,5,3,3] - 2 * defect P 5 [5,4,4,3] +
    1 * defect P 5 [5,4,3,3,2] + 1 / 3 * defect P 5 [5,3,3,3,3] +
    1 / 3 * defect P 5 [4,4,3,3,3] - 1 / 12 * defect P 5 [4,3,3,3,3,2] -
    1 / 120 * defect P 5 [3,3,3,3,3,3] = 0 :=
  (interp6 (eq56 P)).2.1

theorem row542 (P : PsiTheory) :
    450 * defect P 5 [12,2] + 25 * defect P 5 [11,3] - 150 * defect P 5 [11,2,2] +
    202 * defect P 5 [10,4] - 220 * defect P 5 [10,3,2] + 64 * defect P 5 [9,5] -
    154 * defect P 5 [9,4,2] - 33 / 2 * defect P 5 [9,3,3] + 60 * defect P 5 [9,3,2,2] +
    90 * defect P 5 [8,6] - 126 * defect P 5 [8,5,2] - 88 * defect P 5 [8,4,3] +
    12 * defect P 5 [8,4,2,2] + 48 * defect P 5 [8,3,3,2] + 81 / 2 * defect P 5 [7,7] -
    108 * defect P 5 [7,6,2] - 49 * defect P 5 [7,5,3] + 21 * defect P 5 [7,5,2,2] -
    38 * defect P 5 [7,4,4] + 58 * defect P 5 [7,4,3,2] + 5 * defect P 5 [7,3,3,3] -
    9 * defect P 5 [7,3,3,2,2] - 24 * defect P 5 [6,6,3] + 9 * defect P 5 [6,6,2,2] -
    58 * defect P 5 [6,5,4] + 54 * defect P 5 [6,5,3,2] + 14 * defect P 5 [6,4,4,2] +
    18 * defect P 5 [6,4,3,3] - 6 * defect P 5 [6,4,3,2,2] - 6 * defect P 5 [6,3,3,3,2] -
    8 * defect P 5 [5,5,5] + 15 * defect P 5 [5,5,4,2] + 33 / 4 * defect P 5 [5,5,3,3] -
    3 * defect P 5 [5,5,3,2,2] + 15 * defect P 5 [5,4,4,3] - 1 * defect P 5 [5,4,4,2,2] -
    10 * defect P 5 [5,4,3,3,2] - 11 / 12 * defect P 5 [5,3,3,3,3] +
    1 / 2 * defect P 5 [5,3,3,3,2,2] + 1 * defect P 5 [4,4,4,4] - 2 * defect P 5 [4,4,4,3,2] -
    4 / 3 * defect P 5 [4,4,3,3,3] + 1 / 2 * defect P 5 [4,4,3,3,2,2] +
    5 / 12 * defect P 5 [4,3,3,3,3,2] + 1 / 48 * defect P 5 [3,3,3,3,3,3] = 0 :=
  (interp6 (eq56 P)).2.2.1

theorem row533 (P : PsiTheory) :
    1200 * defect P 5 [11,2,2] + 200 * defect P 5 [10,3,2] - 200 * defect P 5 [10,2,2,2] +
    632 * defect P 5 [9,4,2] + 8 * defect P 5 [9,3,3] - 360 * defect P 5 [9,3,2,2] +
    294 * defect P 5 [8,5,2] + 74 * defect P 5 [8,4,3] - 204 * defect P 5 [8,4,2,2] -
    78 * defect P 5 [8,3,3,2] + 40 * defect P 5 [8,3,2,2,2] + 258 * defect P 5 [7,6,2] +
    36 * defect P 5 [7,5,3] - 150 * defect P 5 [7,5,2,2] + 66 * defect P 5 [7,4,4] -
    170 * defect P 5 [7,4,3,2] + 12 * defect P 5 [7,4,2,2,2] - 14 / 3 * defect P 5 [7,3,3,3] +
    42 * defect P 5 [7,3,3,2,2] + 18 * defect P 5 [6,6,3] - 66 * defect P 5 [6,6,2,2] +
    86 * defect P 5 [6,5,4] - 126 * defect P 5 [6,5,3,2] + 10 * defect P 5 [6,5,2,2,2] -
    64 * defect P 5 [6,4,4,2] - 24 * defect P 5 [6,4,3,3] + 42 * defect P 5 [6,4,3,2,2] +
    12 * defect P 5 [6,3,3,3,2] - 2 * defect P 5 [6,3,3,2,2,2] + 32 / 3 * defect P 5 [5,5,5] -
    54 * defect P 5 [5,5,4,2] - 10 * defect P 5 [5,5,3,3] + 18 * defect P 5 [5,5,3,2,2] -
    24 * defect P 5 [5,4,4,3] + 12 * defect P 5 [5,4,4,2,2] + 24 * defect P 5 [5,4,3,3,2] -
    2 * defect P 5 [5,4,3,2,2,2] + 7 / 6 * defect P 5 [5,3,3,3,3] -
    2 * defect P 5 [5,3,3,3,2,2] - 2 * defect P 5 [4,4,4,4] + 6 * defect P 5 [4,4,4,3,2] -
    2 / 9 * defect P 5 [4,4,4,2,2,2] + 2 * defect P 5 [4,4,3,3,3] -
    2 * defect P 5 [4,4,3,3,2,2] - 5 / 6 * defect P 5 [4,3,3,3,3,2] -
    1 / 36 * defect P 5 [3,3,3,3,3,3] = 0 :=
  (interp6 (eq56 P)).2.2.2.1

theorem row524 (P : PsiTheory) :
    900 * defect P 5 [10,2,2,2] + 300 * defect P 5 [9,3,2,2] - 75 * defect P 5 [9,2,2,2,2] +
    372 * defect P 5 [8,4,2,2] + 36 * defect P 5 [8,3,3,2] - 140 * defect P 5 [8,3,2,2,2] +
    219 * defect P 5 [7,5,2,2] + 114 * defect P 5 [7,4,3,2] - 64 * defect P 5 [7,4,2,2,2] +
    3 / 2 * defect P 5 [7,3,3,3] - 57 * defect P 5 [7,3,3,2,2] + 5 * defect P 5 [7,3,2,2,2,2] +
    93 * defect P 5 [6,6,2,2] + 78 * defect P 5 [6,5,3,2] - 44 * defect P 5 [6,5,2,2,2] +
    50 * defect P 5 [6,4,4,2] + 10 * defect P 5 [6,4,3,3] - 66 * defect P 5 [6,4,3,2,2] +
    2 * defect P 5 [6,4,2,2,2,2] - 10 * defect P 5 [6,3,3,3,2] + 6 * defect P 5 [6,3,3,2,2,2] +
    40 * defect P 5 [5,5,4,2] + 4 * defect P 5 [5,5,3,3] - 27 * defect P 5 [5,5,3,2,2] +
    3 / 4 * defect P 5 [5,5,2,2,2,2] + 11 * defect P 5 [5,4,4,3] - 21 * defect P 5 [5,4,4,2,2] -
    22 * defect P 5 [5,4,3,3,2] + 6 * defect P 5 [5,4,3,2,2,2] -
    17 / 24 * defect P 5 [5,3,3,3,3] + 3 * defect P 5 [5,3,3,3,2,2] + 1 * defect P 5 [4,4,4,4] -
    6 * defect P 5 [4,4,4,3,2] + 2 / 3 * defect P 5 [4,4,4,2,2,2] -
    4 / 3 * defect P 5 [4,4,3,3,3] + 3 * defect P 5 [4,4,3,3,2,2] +
    5 / 6 * defect P 5 [4,3,3,3,3,2] + 1 / 48 * defect P 5 [3,3,3,3,3,3] = 0 :=
  (interp6 (eq56 P)).2.2.2.2.1

theorem row515 (P : PsiTheory) :
    180 * defect P 5 [9,2,2,2,2] + 100 * defect P 5 [8,3,2,2,2] -
    6 * defect P 5 [8,2,2,2,2,2] + 52 * defect P 5 [7,4,2,2,2] + 24 * defect P 5 [7,3,3,2,2] -
    10 * defect P 5 [7,3,2,2,2,2] + 34 * defect P 5 [6,5,2,2,2] + 30 * defect P 5 [6,4,3,2,2] -
    4 * defect P 5 [6,4,2,2,2,2] + 3 * defect P 5 [6,3,3,3,2] - 6 * defect P 5 [6,3,3,2,2,2] +
    12 * defect P 5 [5,5,3,2,2] - 3 / 2 * defect P 5 [5,5,2,2,2,2] +
    10 * defect P 5 [5,4,4,2,2] + 7 * defect P 5 [5,4,3,3,2] - 6 * defect P 5 [5,4,3,2,2,2] +
    1 / 6 * defect P 5 [5,3,3,3,3] - 2 * defect P 5 [5,3,3,3,2,2] + 2 * defect P 5 [4,4,4,3,2] -
    2 / 3 * defect P 5 [4,4,4,2,2,2] + 1 / 3 * defect P 5 [4,4,3,3,3] -
    2 * defect P 5 [4,4,3,3,2,2] - 5 / 12 * defect P 5 [4,3,3,3,3,2] -
    1 / 120 * defect P 5 [3,3,3,3,3,3] = 0 :=
  (interp6 (eq56 P)).2.2.2.2.2

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
