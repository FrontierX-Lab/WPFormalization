import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextQuadLower
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFive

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
theorem tau_five (hg : 4 ≤ g) :
    P.psi g [5, r] =
      (288 * (g : ℝ) ^ 5 - 1296 * g ^ 4 + 2292 * g ^ 3 - 2124 * g ^ 2 +
        1225 * g - 385) / 385 * T := by
  have h := five P g (3 * g - 6) (by omega)
  have he : ((3 * g - 6 : ℕ) : ℝ) = 3 * (g : ℝ) - 6 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [show 3 * g - 6 + 4 = 3 * g - 2 by omega, he,
    single_three P (g := g - 1) (by omega),
    P.dilaton _ _ (by simp [Stable]; omega),
    lower_two P g hg, lower_three P g hg, Nat.cast_sub (show 1 ≤ g by omega),
    Nat.cast_one] at h
  simp only [List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_zero, Nat.cast_one] at h
  linear_combination h / 10395

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
