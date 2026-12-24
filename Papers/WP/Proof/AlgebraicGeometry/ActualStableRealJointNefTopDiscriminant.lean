import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefTopReduction

/-! A positive cubic is the exact gap between the last three one-point moments. -/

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

theorem top_discriminant (hg : 2 ≤ g) :
    A ^ 2 - (C - B) * T =
      (192 * ((g : ℝ) - 2) ^ 3 + 912 * ((g : ℝ) - 2) ^ 2 +
        1567 * ((g : ℝ) - 2) + 1022) / 175 * T ^ 2 := by
  have h₁ := two_two P g (3 * g - 4) hg
  have h₂ := three P g (3 * g - 4) hg
  have he : ((3 * g - 4 : ℕ) : ℝ) = 3 * (g : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [show 3 * g - 4 + 1 = 3 * g - 3 by omega, previous_two P g hg,
    previous P g hg, he, tau_two P g (by omega)] at h₁
  rw [show 3 * g - 4 + 2 = 3 * g - 2 by omega, zero_one P (g - 1) (by omega),
    previous P g hg, he, Nat.cast_sub (show 1 ≤ g by omega), Nat.cast_one] at h₂
  rw [tau_two P g (by omega)]
  linear_combination -T / 15 * h₁ - 4 * T / 315 * h₂

theorem strict_top (hg : 2 ≤ g) : (C - B) * T < A ^ 2 := by
  have hT : 0 < T := by
    have ht : 0 < pure P g [3 * g - 2] := by
      rw [WP.one_point P g (by omega)]
      positivity
    simpa [pure] using ht
  have hg' : 0 ≤ (g : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hg)
  apply sub_pos.mp
  rw [top_discriminant P g hg]
  positivity

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
