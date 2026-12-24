import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextStrings
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFour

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

theorem smaller (hg : 2 ≤ g) : H = 24 * (g : ℝ) * T := by
  have h := previous P g hg
  rw [zero P (g - 1) (by omega),
    show ((3 * g - 4 : ℕ) : ℤ) - 1 = ((3 * g - 5 : ℕ) : ℤ) by omega] at h
  exact h

theorem next_two (hg : 2 ≤ g) :
    U = (2 * ((g : ℝ) - 1) - 1 +
      (12 * ((g : ℝ) - 1) ^ 2 - 12 * (g - 1) + 5) / 5) * H := by
  rw [single_two P (g := g - 1) (by omega), P.dilaton _ _ (by simp [Stable]; omega),
    show ((3 * g - 5 : ℕ) : ℤ) - 1 = ((3 * (g - 1) - 3 : ℕ) : ℤ) by omega,
    tau_two P (g - 1) (by omega),
    show 3 * (g - 1) - 2 = 3 * g - 5 by omega, Nat.cast_sub (show 1 ≤ g by omega)]
  simp only [List.length_singleton, Nat.cast_one]
  ring

theorem tau_four (hg : 3 ≤ g) :
    D = (48 * (g : ℝ) ^ 4 - 144 * g ^ 3 + 166 * g ^ 2 - 105 * g + 35) / 35 * T := by
  have h := four P g (3 * g - 5) (by omega)
  have he : ((3 * g - 5 : ℕ) : ℝ) = 3 * (g : ℝ) - 5 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [show 3 * g - 5 + 3 = 3 * g - 2 by omega,he,next_two P g (by omega),
    P.dilaton _ _ (by simp [Stable]; omega),P.dilaton _ _ (by simp [Stable]; omega),
    smaller P g (by omega), Nat.cast_sub (show 1 ≤ g by omega)] at h
  simp only [List.length_cons,List.length_nil,
    Nat.cast_add,Nat.cast_zero,Nat.cast_one] at h
  linear_combination h / 945

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
