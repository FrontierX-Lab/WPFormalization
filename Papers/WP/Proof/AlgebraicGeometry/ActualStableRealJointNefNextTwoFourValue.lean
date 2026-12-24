import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFiveValue
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextTwoFour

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
theorem tau_two_four (hg : 4 ≤ g) :
    P.psi g [2, 4, r] =
      (576 * (g : ℝ) ^ 6 - 2592 * g ^ 5 + 4680 * g ^ 4 - 4680 * g ^ 3 +
        3074 * g ^ 2 - 1058 * g) / 175 * T := by
  have h := two_four P g (3 * g - 6) (by omega)
  have he : ((3 * g - 6 : ℕ) : ℝ) = 3 * (g : ℝ) - 6 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [show 3 * g - 6 + 1 = 3 * g - 5 by omega, he,
    tau_five P g hg, tau_four P g (by omega),
    double_four P (g := g - 1) (by omega),
    lower_two P g hg, lower_three P g hg,
    show r - 2 = ((3 * (g - 1) - 5 : ℕ) : ℤ) by omega,
    tau_four P (g - 1) (by omega), show 3 * (g - 1) - 2 = 3 * g - 5 by omega,
    smaller P g (by omega), Nat.cast_sub (show 1 ≤ g by omega),
    Nat.cast_one] at h
  linear_combination h / 15

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
