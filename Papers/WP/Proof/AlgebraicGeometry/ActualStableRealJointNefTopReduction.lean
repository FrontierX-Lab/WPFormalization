import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefTopString
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefTopDVV

/-! Reduce all lower-genus terms to the original one-point value. -/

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
local notation "Y" => PsiTheory.psi P (g - 1) [0, ((3 * g - 4 : ℕ) : ℤ)]
local notation "Z" => PsiTheory.psi P (g - 1) [1, 0, ((3 * g - 4 : ℕ) : ℤ)]
local notation "W" => PsiTheory.psi P (g - 1) [0, 0, 2, ((3 * g - 4 : ℕ) : ℤ)]

theorem tau_two (hg : 1 ≤ g) :
    A = (12 * (g : ℝ) ^ 2 - 12 * g + 5) / 5 * T := by
  linear_combination top_anchor_psi_formula P g hg / 15

theorem previous (hg : 2 ≤ g) : Y = 24 * (g : ℝ) * T := by
  have h := top_anchor_nonseparating_value P g (by omega)
  rw [top_anchor_two_zero_string P (g - 1) _ (by omega)] at h
  rw [zero P (g - 1) (by omega)]
  rwa [show ((3 * g - 4 : ℕ) : ℤ) - 1 = ((3 * g - 3 : ℕ) : ℤ) - 2 by omega]

theorem previous_two (hg : 2 ≤ g) :
    W = (1 + 2 * (2 * ((g : ℝ) - 1) - 1) +
      (12 * ((g : ℝ) - 1) ^ 2 - 12 * (g - 1) + 5) / 5) * Y := by
  have h : 1 ≤ g - 1 := by omega
  rw [two_strings P (g - 1) h, zero P (g - 1) h,
    show ((3 * g - 4 : ℕ) : ℤ) - 1 = ((3 * (g - 1) - 2 : ℕ) : ℤ) by omega,
    show ((3 * g - 4 : ℕ) : ℤ) - 2 = ((3 * (g - 1) - 3 : ℕ) : ℤ) by omega,
    tau_two P (g - 1) h, P.dilaton _ _ (by simp [Stable]; omega),
    Nat.cast_sub (show 1 ≤ g by omega)]
  simp only [List.length_singleton, Nat.cast_one]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
