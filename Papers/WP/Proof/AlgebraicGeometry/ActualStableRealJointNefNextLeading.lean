import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextSums

/-! Exact one-point intersections with three logarithmic insertions. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External
variable (P : PsiTheory)

variable (g : ℕ)
local notation "T" => PsiTheory.psi P g [((3 * g - 2 : ℕ) : ℤ)]
local notation "A" => PsiTheory.psi P g [2, ((3 * g - 3 : ℕ) : ℤ)]
local notation "B" => PsiTheory.psi P g [3, ((3 * g - 4 : ℕ) : ℤ)]
local notation "C" => PsiTheory.psi P g [2, 2, ((3 * g - 4 : ℕ) : ℤ)]
local notation "D" => PsiTheory.psi P g [4, ((3 * g - 5 : ℕ) : ℤ)]
local notation "E" => PsiTheory.psi P g [2, 3, ((3 * g - 5 : ℕ) : ℤ)]
local notation "F" => PsiTheory.psi P g [2, 2, 2, ((3 * g - 5 : ℕ) : ℤ)]
local notation "H" => PsiTheory.psi P (g - 1) [((3 * g - 5 : ℕ) : ℤ)]
local notation "U" => PsiTheory.psi P (g - 1) [0, 2, ((3 * g - 5 : ℕ) : ℤ)]

theorem tau_three (hg : 2 ≤ g) :
    B = (72 * (g : ℝ) ^ 3 - 132 * g ^ 2 + 95 * g - 35) / 35 * T := by
  have h := three P g (3 * g - 4) hg
  have he : ((3 * g - 4 : ℕ) : ℝ) = 3 * (g : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [show 3 * g - 4 + 2 = 3 * g - 2 by omega, zero_one P (g - 1) (by omega),
    previous P g hg, he, Nat.cast_sub (show 1 ≤ g by omega), Nat.cast_one] at h
  linear_combination h / 105

theorem tau_two_two (hg : 2 ≤ g) :
    C = (144 * (g : ℝ) ^ 4 - 264 * g ^ 3 + 204 * g ^ 2 - 84 * g) / 25 * T := by
  have h := two_two P g (3 * g - 4) hg
  have he : ((3 * g - 4 : ℕ) : ℝ) = 3 * (g : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [show 3 * g - 4 + 1 = 3 * g - 3 by omega, previous_two P g hg,
    previous P g hg, he, tau_two P g (by omega), tau_three P g hg] at h
  linear_combination h / 15

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
