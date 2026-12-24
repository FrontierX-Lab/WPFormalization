import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextTripleValue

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

def thirdDiscriminant (x : ℝ) :=
  (157313550 + 417506017 * x + 476152013 * x ^ 2 + 302836080 * x ^ 3 +
    116114016 * x ^ 4 + 26859024 * x ^ 5 + 3472128 * x ^ 6 + 193536 * x ^ 7) / 30625

set_option maxHeartbeats 500000 in
-- Compare the full seventh-degree expansion after moving the origin to genus three.
theorem third_gap (hg : 3 ≤ g) :
    (C - B) ^ 2 - (F - 3 * E + D) * A =
      thirdDiscriminant ((g : ℝ) - 3) * T ^ 2 := by
  rw [tau_two_two P g (by omega), tau_three P g (by omega), tau_two_two_two P g hg,
    tau_two_three P g hg, tau_four P g hg, tau_two P g (by omega), thirdDiscriminant]
  ring

theorem strict_third (hg : 3 ≤ g) : (F - 3 * E + D) * A < (C - B) ^ 2 := by
  have hT : 0 < T := by
    have ht : 0 < pure P g [3 * g - 2] := by
      rw [WP.one_point P g (by omega)]
      positivity
    simpa [pure] using ht
  have hg' : 0 ≤ (g : ℝ) - 3 := sub_nonneg.mpr (by exact_mod_cast hg)
  apply sub_pos.mp
  rw [third_gap P g hg,thirdDiscriminant]
  positivity

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
