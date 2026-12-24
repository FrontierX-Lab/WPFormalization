import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG7Rows4

/-! Genus 7. Apply the exact rational bounds to all ordered positions. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

private theorem genus7_ordered_2 (v : ℕ) (hs : 2 ≤ v) (ht : 2 + v ≤ 20) :
    -0.10 * Progression.W P 7 (2 + v - 1) ≤ Progression.G P 7 2 v ∧
    Progression.G P 7 2 v ≤ upper 7 * Progression.W P 7 (2 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 7) (by decide) (k := 2 + v - 1) (by omega)
  have hv : v ≤ 18 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus7_row_4, genus7_row_5, genus7_row_6, genus7_row_7, genus7_row_8,
      genus7_row_9, genus7_row_10, genus7_row_11, genus7_row_12, genus7_row_13, genus7_row_14,
      genus7_row_15, genus7_row_16, genus7_row_17, genus7_row_18, genus7_row_19, genus7_row_20]
      at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus7_ordered_3 (v : ℕ) (hs : 3 ≤ v) (ht : 3 + v ≤ 20) :
    -0.10 * Progression.W P 7 (3 + v - 1) ≤ Progression.G P 7 3 v ∧
    Progression.G P 7 3 v ≤ upper 7 * Progression.W P 7 (3 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 7) (by decide) (k := 3 + v - 1) (by omega)
  have hv : v ≤ 17 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus7_row_6, genus7_row_7, genus7_row_8, genus7_row_9, genus7_row_10,
      genus7_row_11, genus7_row_12, genus7_row_13, genus7_row_14, genus7_row_15, genus7_row_16,
      genus7_row_17, genus7_row_18, genus7_row_19, genus7_row_20] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus7_ordered_4 (v : ℕ) (hs : 4 ≤ v) (ht : 4 + v ≤ 20) :
    -0.10 * Progression.W P 7 (4 + v - 1) ≤ Progression.G P 7 4 v ∧
    Progression.G P 7 4 v ≤ upper 7 * Progression.W P 7 (4 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 7) (by decide) (k := 4 + v - 1) (by omega)
  have hv : v ≤ 16 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus7_row_8, genus7_row_9, genus7_row_10, genus7_row_11, genus7_row_12,
      genus7_row_13, genus7_row_14, genus7_row_15, genus7_row_16, genus7_row_17, genus7_row_18,
      genus7_row_19, genus7_row_20] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus7_ordered_5 (v : ℕ) (hs : 5 ≤ v) (ht : 5 + v ≤ 20) :
    -0.10 * Progression.W P 7 (5 + v - 1) ≤ Progression.G P 7 5 v ∧
    Progression.G P 7 5 v ≤ upper 7 * Progression.W P 7 (5 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 7) (by decide) (k := 5 + v - 1) (by omega)
  have hv : v ≤ 15 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus7_row_10, genus7_row_11, genus7_row_12, genus7_row_13, genus7_row_14,
      genus7_row_15, genus7_row_16, genus7_row_17, genus7_row_18, genus7_row_19, genus7_row_20]
      at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus7_ordered_6 (v : ℕ) (hs : 6 ≤ v) (ht : 6 + v ≤ 20) :
    -0.10 * Progression.W P 7 (6 + v - 1) ≤ Progression.G P 7 6 v ∧
    Progression.G P 7 6 v ≤ upper 7 * Progression.W P 7 (6 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 7) (by decide) (k := 6 + v - 1) (by omega)
  have hv : v ≤ 14 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus7_row_12, genus7_row_13, genus7_row_14, genus7_row_15, genus7_row_16,
      genus7_row_17, genus7_row_18, genus7_row_19, genus7_row_20] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus7_ordered_7 (v : ℕ) (hs : 7 ≤ v) (ht : 7 + v ≤ 20) :
    -0.10 * Progression.W P 7 (7 + v - 1) ≤ Progression.G P 7 7 v ∧
    Progression.G P 7 7 v ≤ upper 7 * Progression.W P 7 (7 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 7) (by decide) (k := 7 + v - 1) (by omega)
  have hv : v ≤ 13 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus7_row_14, genus7_row_15, genus7_row_16, genus7_row_17, genus7_row_18,
      genus7_row_19, genus7_row_20] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus7_ordered_8 (v : ℕ) (hs : 8 ≤ v) (ht : 8 + v ≤ 20) :
    -0.10 * Progression.W P 7 (8 + v - 1) ≤ Progression.G P 7 8 v ∧
    Progression.G P 7 8 v ≤ upper 7 * Progression.W P 7 (8 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 7) (by decide) (k := 8 + v - 1) (by omega)
  have hv : v ≤ 12 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus7_row_16, genus7_row_17, genus7_row_18, genus7_row_19, genus7_row_20]
      at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus7_ordered_9 (v : ℕ) (hs : 9 ≤ v) (ht : 9 + v ≤ 20) :
    -0.10 * Progression.W P 7 (9 + v - 1) ≤ Progression.G P 7 9 v ∧
    Progression.G P 7 9 v ≤ upper 7 * Progression.W P 7 (9 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 7) (by decide) (k := 9 + v - 1) (by omega)
  have hv : v ≤ 11 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus7_row_18, genus7_row_19, genus7_row_20] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus7_ordered_10 (v : ℕ) (hs : 10 ≤ v) (ht : 10 + v ≤ 20) :
    -0.10 * Progression.W P 7 (10 + v - 1) ≤ Progression.G P 7 10 v ∧
    Progression.G P 7 10 v ≤ upper 7 * Progression.W P 7 (10 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 7) (by decide) (k := 10 + v - 1) (by omega)
  have hv : v ≤ 10 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus7_row_20] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus7_ordered (i v : ℕ) (hi : 2 ≤ i) (hs : i ≤ v) (ht : i + v ≤ 20) :
    -0.10 * Progression.W P 7 (i + v - 1) ≤ Progression.G P 7 i v ∧
    Progression.G P 7 i v ≤ upper 7 * Progression.W P 7 (i + v - 1) := by
  have hi' : i ≤ 10 := by omega
  interval_cases i
  · exact genus7_ordered_2 P v hs ht
  · exact genus7_ordered_3 P v hs ht
  · exact genus7_ordered_4 P v hs ht
  · exact genus7_ordered_5 P v hs ht
  · exact genus7_ordered_6 P v hs ht
  · exact genus7_ordered_7 P v hs ht
  · exact genus7_ordered_8 P v hs ht
  · exact genus7_ordered_9 P v hs ht
  · exact genus7_ordered_10 P v hs ht

theorem genus7_valid : Valid P 7 := by
  intro i v hi hv ht
  rcases le_total i v with h|h
  · exact genus7_ordered P i v hi h ht
  rw [G_symm,add_comm i v]
  exact genus7_ordered P v i hv h (by omega)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
