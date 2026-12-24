import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextThreeThreeValue
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextTwoTwoThree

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
theorem tau_two_two_three (hg : 4 ≤ g) :
    P.psi g [2, 2, 3, r] =
      (10368 * (g : ℝ) ^ 7 - 41472 * g ^ 6 + 62640 * g ^ 5 - 48360 * g ^ 4 +
        18372 * g ^ 3 + 11252 * g ^ 2 - 12800 * g) / 875 * T := by
  have h := two_two_three P g (3 * g - 6) (by omega)
  have he : ((3 * g - 6 : ℕ) : ℝ) = 3 * (g : ℝ) - 6 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [show 3 * g - 6 + 1 = 3 * g - 5 by omega, he,
    tau_three_three P g hg, tau_two_four P g hg,
    tau_two_three P g (by omega), double_two_three P,
    P.dilaton _ _ (by simp [Stable]; omega),
    P.dilaton _ _ (by simp [Stable]; omega),
    single_three P (g := g - 1) (by omega), lower_two P g hg, lower_three P g hg,
    lower_two_two P g hg,
    show r - 2 = ((3 * (g - 1) - 5 : ℕ) : ℤ) by omega,
    tau_two_three P (g - 1) (by omega), show 3 * (g - 1) - 2 = 3 * g - 5 by omega,
    smaller P g (by omega), Nat.cast_sub (show 1 ≤ g by omega),
    Nat.cast_one] at h
  simp only [List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_zero, Nat.cast_one] at h
  linear_combination h / 15

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
