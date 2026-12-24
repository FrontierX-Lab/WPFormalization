import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFourLargeRows

/-! The genus-four base of the connected two-point bounds. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

private theorem four_ordered (i v : ℕ) (hi : 2 ≤ i) (hs : i ≤ v) (ht : i + v ≤ 11) :
    -0.10 * Progression.W P 4 (i + v - 1) ≤ Progression.G P 4 i v ∧
    Progression.G P 4 i v ≤ upper 4 * Progression.W P 4 (i + v - 1) := by
  have hw := Progression.W_nonneg P (g := 4) (by decide) (k := i + v - 1) (by omega)
  have hi' : i ≤ 5 := by omega
  have hv : v ≤ 11 - i := by omega
  interval_cases i <;> norm_num at hv <;> interval_cases v
  all_goals
    norm_num [upper,four_row_4,four_row_5,four_row_6,four_row_7,four_row_8,four_row_9,
      four_row_10,four_row_11] at hw ⊢
    constructor <;> linarith only [hw]

theorem four_valid : Valid P 4 := by
  intro i v hi hv ht
  rcases le_total i v with h|h
  · exact four_ordered P i v hi h ht
  rw [G_symm,add_comm i v]
  exact four_ordered P v i hv h (by omega)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
