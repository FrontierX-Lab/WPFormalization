import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFourStrings

/-! Fourth logarithmic moment at every genus at least four. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External
variable (P : PsiTheory)

variable (g : ℕ)
local notation "r" => ((3 * g - 6 : ℕ) : ℤ)
local notation "T" => PsiTheory.psi P g [((3 * g - 2 : ℕ) : ℤ)]

theorem lower_two (hg : 4 ≤ g) :
    P.psi (g - 1) [2, r] =
      (12 * ((g : ℝ) - 1) ^ 2 - 12 * (g - 1) + 5) / 5 * (24 * g * T) := by
  rw [show 3 * g - 6 = 3 * (g - 1) - 3 by omega,
    tau_two P (g - 1) (by omega), show 3 * (g - 1) - 2 = 3 * g - 5 by omega,
    smaller P g (by omega), Nat.cast_sub (by omega), Nat.cast_one]

theorem lower_three (hg : 4 ≤ g) :
    P.psi (g - 1) [3, r - 1] =
      (72 * ((g : ℝ) - 1) ^ 3 - 132 * (g - 1) ^ 2 + 95 * (g - 1) - 35) / 35 *
        (24 * g * T) := by
  rw [show r - 1 = ((3 * (g - 1) - 4 : ℕ) : ℤ) by omega,
    tau_three P (g - 1) (by omega), show 3 * (g - 1) - 2 = 3 * g - 5 by omega,
    smaller P g (by omega), Nat.cast_sub (by omega), Nat.cast_one]

theorem lower_two_two (hg : 4 ≤ g) :
    P.psi (g - 1) [2, 2, r - 1] =
      (144 * ((g : ℝ) - 1) ^ 4 - 264 * (g - 1) ^ 3 + 204 * (g - 1) ^ 2 -
        84 * (g - 1)) / 25 * (24 * g * T) := by
  rw [show r - 1 = ((3 * (g - 1) - 4 : ℕ) : ℤ) by omega,
    tau_two_two P (g - 1) (by omega), show 3 * (g - 1) - 2 = 3 * g - 5 by omega,
    smaller P g (by omega), Nat.cast_sub (by omega), Nat.cast_one]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
