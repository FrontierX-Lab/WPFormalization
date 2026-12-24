import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextTwoThree
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextLeading
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFourth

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

theorem tau_two_three (hg : 3 ≤ g) :
    E = (864 * (g : ℝ) ^ 5 - 2592 * g ^ 4 + 3132 * g ^ 3 - 2182 * g ^ 2 + 778 * g) / 175 * T := by
  have h := two_three P g (3 * g - 5) (by omega)
  have he : ((3 * g - 5 : ℕ) : ℝ) = 3 * (g : ℝ) - 5 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hg₁ : 2 ≤ g - 1 := by omega
  rw [show 3 * g - 5 + 1 = 3 * g - 4 by omega,he,tau_four P g hg,
    tau_three P g (by omega),double_three P (g := g - 1) (by omega),
    P.dilaton _ _ (by simp [Stable]; omega),
    show ((3 * g - 5 : ℕ) : ℤ) - 1 = ((3 * (g - 1) - 3 : ℕ) : ℤ) by omega,
    show ((3 * g - 5 : ℕ) : ℤ) - 2 = ((3 * (g - 1) - 4 : ℕ) : ℤ) by omega,
    tau_two P (g - 1) (by omega),tau_three P (g - 1) hg₁,
    show 3 * (g - 1) - 2 = 3 * g - 5 by omega, smaller P g (by omega),
    Nat.cast_sub (show 1 ≤ g by omega),List.length_singleton,Nat.cast_one] at h
  linear_combination h / 15

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
