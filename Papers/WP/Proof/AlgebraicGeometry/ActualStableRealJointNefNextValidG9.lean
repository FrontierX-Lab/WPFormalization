import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG9Rows9

/-! Genus 9. Apply the exact rational bounds to all ordered positions. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

private theorem genus9_ordered_2 (v : ℕ) (hs : 2 ≤ v) (ht : 2 + v ≤ 26) :
    -0.10 * Progression.W P 9 (2 + v - 1) ≤ Progression.G P 9 2 v ∧
    Progression.G P 9 2 v ≤ upper 9 * Progression.W P 9 (2 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 9) (by decide) (k := 2 + v - 1) (by omega)
  have hv : v ≤ 24 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus9_row_4, genus9_row_5, genus9_row_6, genus9_row_7, genus9_row_8,
      genus9_row_9, genus9_row_10, genus9_row_11, genus9_row_12, genus9_row_13, genus9_row_14,
      genus9_row_15, genus9_row_16, genus9_row_17, genus9_row_18, genus9_row_19, genus9_row_20,
      genus9_row_21, genus9_row_22, genus9_row_23, genus9_row_24, genus9_row_25, genus9_row_26]
      at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus9_ordered_3 (v : ℕ) (hs : 3 ≤ v) (ht : 3 + v ≤ 26) :
    -0.10 * Progression.W P 9 (3 + v - 1) ≤ Progression.G P 9 3 v ∧
    Progression.G P 9 3 v ≤ upper 9 * Progression.W P 9 (3 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 9) (by decide) (k := 3 + v - 1) (by omega)
  have hv : v ≤ 23 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus9_row_6, genus9_row_7, genus9_row_8, genus9_row_9, genus9_row_10,
      genus9_row_11, genus9_row_12, genus9_row_13, genus9_row_14, genus9_row_15, genus9_row_16,
      genus9_row_17, genus9_row_18, genus9_row_19, genus9_row_20, genus9_row_21, genus9_row_22,
      genus9_row_23, genus9_row_24, genus9_row_25, genus9_row_26] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus9_ordered_4 (v : ℕ) (hs : 4 ≤ v) (ht : 4 + v ≤ 26) :
    -0.10 * Progression.W P 9 (4 + v - 1) ≤ Progression.G P 9 4 v ∧
    Progression.G P 9 4 v ≤ upper 9 * Progression.W P 9 (4 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 9) (by decide) (k := 4 + v - 1) (by omega)
  have hv : v ≤ 22 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus9_row_8, genus9_row_9, genus9_row_10, genus9_row_11, genus9_row_12,
      genus9_row_13, genus9_row_14, genus9_row_15, genus9_row_16, genus9_row_17, genus9_row_18,
      genus9_row_19, genus9_row_20, genus9_row_21, genus9_row_22, genus9_row_23, genus9_row_24,
      genus9_row_25, genus9_row_26] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus9_ordered_5 (v : ℕ) (hs : 5 ≤ v) (ht : 5 + v ≤ 26) :
    -0.10 * Progression.W P 9 (5 + v - 1) ≤ Progression.G P 9 5 v ∧
    Progression.G P 9 5 v ≤ upper 9 * Progression.W P 9 (5 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 9) (by decide) (k := 5 + v - 1) (by omega)
  have hv : v ≤ 21 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus9_row_10, genus9_row_11, genus9_row_12, genus9_row_13, genus9_row_14,
      genus9_row_15, genus9_row_16, genus9_row_17, genus9_row_18, genus9_row_19, genus9_row_20,
      genus9_row_21, genus9_row_22, genus9_row_23, genus9_row_24, genus9_row_25, genus9_row_26]
      at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus9_ordered_6 (v : ℕ) (hs : 6 ≤ v) (ht : 6 + v ≤ 26) :
    -0.10 * Progression.W P 9 (6 + v - 1) ≤ Progression.G P 9 6 v ∧
    Progression.G P 9 6 v ≤ upper 9 * Progression.W P 9 (6 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 9) (by decide) (k := 6 + v - 1) (by omega)
  have hv : v ≤ 20 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus9_row_12, genus9_row_13, genus9_row_14, genus9_row_15, genus9_row_16,
      genus9_row_17, genus9_row_18, genus9_row_19, genus9_row_20, genus9_row_21, genus9_row_22,
      genus9_row_23, genus9_row_24, genus9_row_25, genus9_row_26] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus9_ordered_7 (v : ℕ) (hs : 7 ≤ v) (ht : 7 + v ≤ 26) :
    -0.10 * Progression.W P 9 (7 + v - 1) ≤ Progression.G P 9 7 v ∧
    Progression.G P 9 7 v ≤ upper 9 * Progression.W P 9 (7 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 9) (by decide) (k := 7 + v - 1) (by omega)
  have hv : v ≤ 19 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus9_row_14, genus9_row_15, genus9_row_16, genus9_row_17, genus9_row_18,
      genus9_row_19, genus9_row_20, genus9_row_21, genus9_row_22, genus9_row_23, genus9_row_24,
      genus9_row_25, genus9_row_26] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus9_ordered_8 (v : ℕ) (hs : 8 ≤ v) (ht : 8 + v ≤ 26) :
    -0.10 * Progression.W P 9 (8 + v - 1) ≤ Progression.G P 9 8 v ∧
    Progression.G P 9 8 v ≤ upper 9 * Progression.W P 9 (8 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 9) (by decide) (k := 8 + v - 1) (by omega)
  have hv : v ≤ 18 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus9_row_16, genus9_row_17, genus9_row_18, genus9_row_19, genus9_row_20,
      genus9_row_21, genus9_row_22, genus9_row_23, genus9_row_24, genus9_row_25, genus9_row_26]
      at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus9_ordered_9 (v : ℕ) (hs : 9 ≤ v) (ht : 9 + v ≤ 26) :
    -0.10 * Progression.W P 9 (9 + v - 1) ≤ Progression.G P 9 9 v ∧
    Progression.G P 9 9 v ≤ upper 9 * Progression.W P 9 (9 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 9) (by decide) (k := 9 + v - 1) (by omega)
  have hv : v ≤ 17 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus9_row_18, genus9_row_19, genus9_row_20, genus9_row_21, genus9_row_22,
      genus9_row_23, genus9_row_24, genus9_row_25, genus9_row_26] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus9_ordered_10 (v : ℕ) (hs : 10 ≤ v) (ht : 10 + v ≤ 26) :
    -0.10 * Progression.W P 9 (10 + v - 1) ≤ Progression.G P 9 10 v ∧
    Progression.G P 9 10 v ≤ upper 9 * Progression.W P 9 (10 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 9) (by decide) (k := 10 + v - 1) (by omega)
  have hv : v ≤ 16 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus9_row_20, genus9_row_21, genus9_row_22, genus9_row_23, genus9_row_24,
      genus9_row_25, genus9_row_26] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus9_ordered_11 (v : ℕ) (hs : 11 ≤ v) (ht : 11 + v ≤ 26) :
    -0.10 * Progression.W P 9 (11 + v - 1) ≤ Progression.G P 9 11 v ∧
    Progression.G P 9 11 v ≤ upper 9 * Progression.W P 9 (11 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 9) (by decide) (k := 11 + v - 1) (by omega)
  have hv : v ≤ 15 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus9_row_22, genus9_row_23, genus9_row_24, genus9_row_25, genus9_row_26]
      at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus9_ordered_12 (v : ℕ) (hs : 12 ≤ v) (ht : 12 + v ≤ 26) :
    -0.10 * Progression.W P 9 (12 + v - 1) ≤ Progression.G P 9 12 v ∧
    Progression.G P 9 12 v ≤ upper 9 * Progression.W P 9 (12 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 9) (by decide) (k := 12 + v - 1) (by omega)
  have hv : v ≤ 14 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus9_row_24, genus9_row_25, genus9_row_26] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus9_ordered_13 (v : ℕ) (hs : 13 ≤ v) (ht : 13 + v ≤ 26) :
    -0.10 * Progression.W P 9 (13 + v - 1) ≤ Progression.G P 9 13 v ∧
    Progression.G P 9 13 v ≤ upper 9 * Progression.W P 9 (13 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 9) (by decide) (k := 13 + v - 1) (by omega)
  have hv : v ≤ 13 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus9_row_26] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus9_ordered (i v : ℕ) (hi : 2 ≤ i) (hs : i ≤ v) (ht : i + v ≤ 26) :
    -0.10 * Progression.W P 9 (i + v - 1) ≤ Progression.G P 9 i v ∧
    Progression.G P 9 i v ≤ upper 9 * Progression.W P 9 (i + v - 1) := by
  have hi' : i ≤ 13 := by omega
  interval_cases i
  · exact genus9_ordered_2 P v hs ht
  · exact genus9_ordered_3 P v hs ht
  · exact genus9_ordered_4 P v hs ht
  · exact genus9_ordered_5 P v hs ht
  · exact genus9_ordered_6 P v hs ht
  · exact genus9_ordered_7 P v hs ht
  · exact genus9_ordered_8 P v hs ht
  · exact genus9_ordered_9 P v hs ht
  · exact genus9_ordered_10 P v hs ht
  · exact genus9_ordered_11 P v hs ht
  · exact genus9_ordered_12 P v hs ht
  · exact genus9_ordered_13 P v hs ht

theorem genus9_valid : Valid P 9 := by
  intro i v hi hv ht
  rcases le_total i v with h|h
  · exact genus9_ordered P i v hi h ht
  rw [G_symm,add_comm i v]
  exact genus9_ordered P v i hv h (by omega)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
