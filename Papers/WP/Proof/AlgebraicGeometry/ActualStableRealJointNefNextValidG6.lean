import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG6Rows3

/-! Genus 6. Apply the exact rational bounds to all ordered positions. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

private theorem genus6_ordered_2 (v : ℕ) (hs : 2 ≤ v) (ht : 2 + v ≤ 17) :
    -0.10 * Progression.W P 6 (2 + v - 1) ≤ Progression.G P 6 2 v ∧
    Progression.G P 6 2 v ≤ upper 6 * Progression.W P 6 (2 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 6) (by decide) (k := 2 + v - 1) (by omega)
  have hv : v ≤ 15 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus6_row_4, genus6_row_5, genus6_row_6, genus6_row_7, genus6_row_8,
      genus6_row_9, genus6_row_10, genus6_row_11, genus6_row_12, genus6_row_13, genus6_row_14,
      genus6_row_15, genus6_row_16, genus6_row_17] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus6_ordered_3 (v : ℕ) (hs : 3 ≤ v) (ht : 3 + v ≤ 17) :
    -0.10 * Progression.W P 6 (3 + v - 1) ≤ Progression.G P 6 3 v ∧
    Progression.G P 6 3 v ≤ upper 6 * Progression.W P 6 (3 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 6) (by decide) (k := 3 + v - 1) (by omega)
  have hv : v ≤ 14 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus6_row_6, genus6_row_7, genus6_row_8, genus6_row_9, genus6_row_10,
      genus6_row_11, genus6_row_12, genus6_row_13, genus6_row_14, genus6_row_15, genus6_row_16,
      genus6_row_17] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus6_ordered_4 (v : ℕ) (hs : 4 ≤ v) (ht : 4 + v ≤ 17) :
    -0.10 * Progression.W P 6 (4 + v - 1) ≤ Progression.G P 6 4 v ∧
    Progression.G P 6 4 v ≤ upper 6 * Progression.W P 6 (4 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 6) (by decide) (k := 4 + v - 1) (by omega)
  have hv : v ≤ 13 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus6_row_8, genus6_row_9, genus6_row_10, genus6_row_11, genus6_row_12,
      genus6_row_13, genus6_row_14, genus6_row_15, genus6_row_16, genus6_row_17] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus6_ordered_5 (v : ℕ) (hs : 5 ≤ v) (ht : 5 + v ≤ 17) :
    -0.10 * Progression.W P 6 (5 + v - 1) ≤ Progression.G P 6 5 v ∧
    Progression.G P 6 5 v ≤ upper 6 * Progression.W P 6 (5 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 6) (by decide) (k := 5 + v - 1) (by omega)
  have hv : v ≤ 12 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus6_row_10, genus6_row_11, genus6_row_12, genus6_row_13, genus6_row_14,
      genus6_row_15, genus6_row_16, genus6_row_17] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus6_ordered_6 (v : ℕ) (hs : 6 ≤ v) (ht : 6 + v ≤ 17) :
    -0.10 * Progression.W P 6 (6 + v - 1) ≤ Progression.G P 6 6 v ∧
    Progression.G P 6 6 v ≤ upper 6 * Progression.W P 6 (6 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 6) (by decide) (k := 6 + v - 1) (by omega)
  have hv : v ≤ 11 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus6_row_12, genus6_row_13, genus6_row_14, genus6_row_15, genus6_row_16,
      genus6_row_17] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus6_ordered_7 (v : ℕ) (hs : 7 ≤ v) (ht : 7 + v ≤ 17) :
    -0.10 * Progression.W P 6 (7 + v - 1) ≤ Progression.G P 6 7 v ∧
    Progression.G P 6 7 v ≤ upper 6 * Progression.W P 6 (7 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 6) (by decide) (k := 7 + v - 1) (by omega)
  have hv : v ≤ 10 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus6_row_14, genus6_row_15, genus6_row_16, genus6_row_17] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus6_ordered_8 (v : ℕ) (hs : 8 ≤ v) (ht : 8 + v ≤ 17) :
    -0.10 * Progression.W P 6 (8 + v - 1) ≤ Progression.G P 6 8 v ∧
    Progression.G P 6 8 v ≤ upper 6 * Progression.W P 6 (8 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 6) (by decide) (k := 8 + v - 1) (by omega)
  have hv : v ≤ 9 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus6_row_16, genus6_row_17] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus6_ordered (i v : ℕ) (hi : 2 ≤ i) (hs : i ≤ v) (ht : i + v ≤ 17) :
    -0.10 * Progression.W P 6 (i + v - 1) ≤ Progression.G P 6 i v ∧
    Progression.G P 6 i v ≤ upper 6 * Progression.W P 6 (i + v - 1) := by
  have hi' : i ≤ 8 := by omega
  interval_cases i
  · exact genus6_ordered_2 P v hs ht
  · exact genus6_ordered_3 P v hs ht
  · exact genus6_ordered_4 P v hs ht
  · exact genus6_ordered_5 P v hs ht
  · exact genus6_ordered_6 P v hs ht
  · exact genus6_ordered_7 P v hs ht
  · exact genus6_ordered_8 P v hs ht

theorem genus6_valid : Valid P 6 := by
  intro i v hi hv ht
  rcases le_total i v with h|h
  · exact genus6_ordered P i v hi h ht
  rw [G_symm,add_comm i v]
  exact genus6_ordered P v i hv h (by omega)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
