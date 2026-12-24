import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextTriple
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextTwoThreeValue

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

set_option maxHeartbeats 500000 in
-- The two-string reduction expands a three-pivot expression with nested shifts.
theorem tau_two_two_two (hg : 3 ≤ g) :
    F = (1728 * (g : ℝ) ^ 6 - 4320 * g ^ 5 + 3840 * g ^ 4 - 1560 * g ^ 3 -
        468 * g ^ 2 + 780 * g) / 125 * T := by
  have h := two_two_two P g (3 * g - 5) (by omega)
  have he : ((3 * g - 5 : ℕ) : ℝ) = 3 * (g : ℝ) - 5 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hg₁ : 2 ≤ g - 1 := by omega
  rw [show 3 * g - 5 + 1 = 3 * g - 4 by omega,he,tau_two_three P g hg,
    tau_two_two P g (by omega), double_two_two P,
    P.dilaton _ _ (by simp [Stable]; omega),P.dilaton _ _ (by simp [Stable]; omega),
    P.dilaton _ _ (by simp [Stable]; omega),
    show ((3 * g - 5 : ℕ) : ℤ) - 1 = ((3 * (g - 1) - 3 : ℕ) : ℤ) by omega,
    show ((3 * g - 5 : ℕ) : ℤ) - 2 = ((3 * (g - 1) - 4 : ℕ) : ℤ) by omega,
    next_two P g (by omega), tau_two P (g - 1) (by omega),tau_two_two P (g - 1) hg₁,
    show 3 * (g - 1) - 2 = 3 * g - 5 by omega, smaller P g (by omega),
    Nat.cast_sub (show 1 ≤ g by omega)] at h
  simp only [List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_zero,Nat.cast_one] at h
  linear_combination h / 15

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
