import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextTwoTwoThreeValue
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFourTwos

/-! Fourth logarithmic moment at every genus at least four. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External
variable (P : PsiTheory)

variable (g : ℕ)
local notation "r" => ((3 * g - 6 : ℕ) : ℤ)
local notation "T" => PsiTheory.psi P g [((3 * g - 2 : ℕ) : ℤ)]

set_option maxHeartbeats 800000 in
-- Simultaneous substitution of the lower-genus rows leaves a polynomial identity.
theorem tau_four_twos (hg : 4 ≤ g) :
    P.psi g [2, 2, 2, 2, r] =
      (20736 * (g : ℝ) ^ 8 - 62208 * g ^ 7 + 44352 * g ^ 6 + 23040 * g ^ 5 -
        58416 * g ^ 4 + 56448 * g ^ 3 + 14688 * g ^ 2 - 38640 * g) / 625 * T := by
  have h := four_twos P g (3 * g - 6) (by omega)
  have he : ((3 * g - 6 : ℕ) : ℝ) = 3 * (g : ℝ) - 6 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [show 3 * g - 6 + 1 = 3 * g - 5 by omega, he,
    tau_two_two_three P g hg,
    tau_two_two_two P g (by omega), double_three_twos P, single_two_two P,
    P.dilaton _ _ (by simp [Stable]; omega),
    P.dilaton _ _ (by simp [Stable]),
    P.dilaton _ _ (by simp [Stable]; omega),
    P.dilaton _ _ (by simp [Stable]),
    lower_two P g hg, lower_two_two P g hg,
    show r - 2 = ((3 * (g - 1) - 5 : ℕ) : ℤ) by omega,
    tau_two_two_two P (g - 1) (by omega), show 3 * (g - 1) - 2 = 3 * g - 5 by omega,
    smaller P g (by omega), Nat.cast_sub (show 1 ≤ g by omega),
    Nat.cast_one] at h
  simp only [List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_zero, Nat.cast_one] at h
  linear_combination h / 15

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
