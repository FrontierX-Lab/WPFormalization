import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextTwoFourValue
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextThreeThree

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
theorem tau_three_three (hg : 4 ≤ g) :
    P.psi g [3, 3, r] =
      (5184 * (g : ℝ) ^ 6 - 23328 * g ^ 5 + 42480 * g ^ 4 - 43320 * g ^ 3 +
        28921 * g ^ 2 - 9937 * g) / 1225 * T := by
  have h := three_three P g (3 * g - 6) (by omega)
  have he : ((3 * g - 6 : ℕ) : ℝ) = 3 * (g : ℝ) - 6 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [show 3 * g - 6 + 2 = 3 * g - 4 by omega, he,
    tau_five P g hg, tau_three P g (by omega),
    show P.psi (g - 1) [0, 1, 3, r] = P.psi (g - 1) [1, 0, 3, r] from
      P.symmetry _ _ _ (List.Perm.swap _ _ _),
    P.dilaton _ _ (by simp [Stable]),
    single_three P (g := g - 1) (by omega), lower_two P g hg, lower_three P g hg,
    Nat.cast_sub (show 1 ≤ g by omega),
    Nat.cast_one] at h
  simp only [List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_zero, Nat.cast_one] at h
  linear_combination h / 105

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
