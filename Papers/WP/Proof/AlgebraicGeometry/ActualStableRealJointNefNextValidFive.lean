import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFiveLargeRows

/-! The genus-five base of the connected two-point bounds. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

private theorem five_ordered (i v : ℕ) (hi : 2 ≤ i) (hs : i ≤ v) (ht : i + v ≤ 14) :
    -0.10 * Progression.W P 5 (i + v - 1) ≤ Progression.G P 5 i v ∧
    Progression.G P 5 i v ≤ upper 5 * Progression.W P 5 (i + v - 1) := by
  have hw := Progression.W_nonneg P (g := 5) (by decide) (k := i + v - 1) (by omega)
  have hi' : i ≤ 7 := by omega
  have hv : v ≤ 14 - i := by omega
  interval_cases i <;> norm_num at hv <;> interval_cases v
  all_goals
    norm_num [upper,five_row_4,five_row_5,five_row_6,five_row_7,five_row_8,
      five_row_9,five_row_10,five_row_11,five_row_12,five_row_13,
      five_row_14] at hw ⊢
    constructor <;> linarith only [hw]

theorem five_valid : Valid P 5 := by
  intro i v hi hv ht
  rcases le_total i v with h|h
  · exact five_ordered P i v hi h ht
  rw [G_symm,add_comm i v]
  exact five_ordered P v i hv h (by omega)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
