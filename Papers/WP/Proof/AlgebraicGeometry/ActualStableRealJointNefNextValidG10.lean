import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG10Rows15

/-! Genus 10. Apply the exact rational bounds to all ordered positions. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

private theorem genus10_ordered_2 (v : ℕ) (hs : 2 ≤ v) (ht : 2 + v ≤ 29) :
    -0.10 * Progression.W P 10 (2 + v - 1) ≤ Progression.G P 10 2 v ∧
    Progression.G P 10 2 v ≤ upper 10 * Progression.W P 10 (2 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 10) (by decide) (k := 2 + v - 1) (by omega)
  have hv : v ≤ 27 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus10_row_4, genus10_row_5, genus10_row_6, genus10_row_7, genus10_row_8,
      genus10_row_9, genus10_row_10, genus10_row_11, genus10_row_12, genus10_row_13,
      genus10_row_14, genus10_row_15, genus10_row_16, genus10_row_17, genus10_row_18,
      genus10_row_19, genus10_row_20, genus10_row_21, genus10_row_22, genus10_row_23,
      genus10_row_24, genus10_row_25, genus10_row_26, genus10_row_27, genus10_row_28,
      genus10_row_29] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus10_ordered_3 (v : ℕ) (hs : 3 ≤ v) (ht : 3 + v ≤ 29) :
    -0.10 * Progression.W P 10 (3 + v - 1) ≤ Progression.G P 10 3 v ∧
    Progression.G P 10 3 v ≤ upper 10 * Progression.W P 10 (3 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 10) (by decide) (k := 3 + v - 1) (by omega)
  have hv : v ≤ 26 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus10_row_6, genus10_row_7, genus10_row_8, genus10_row_9, genus10_row_10,
      genus10_row_11, genus10_row_12, genus10_row_13, genus10_row_14, genus10_row_15,
      genus10_row_16, genus10_row_17, genus10_row_18, genus10_row_19, genus10_row_20,
      genus10_row_21, genus10_row_22, genus10_row_23, genus10_row_24, genus10_row_25,
      genus10_row_26, genus10_row_27, genus10_row_28, genus10_row_29] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus10_ordered_4 (v : ℕ) (hs : 4 ≤ v) (ht : 4 + v ≤ 29) :
    -0.10 * Progression.W P 10 (4 + v - 1) ≤ Progression.G P 10 4 v ∧
    Progression.G P 10 4 v ≤ upper 10 * Progression.W P 10 (4 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 10) (by decide) (k := 4 + v - 1) (by omega)
  have hv : v ≤ 25 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus10_row_8, genus10_row_9, genus10_row_10, genus10_row_11,
      genus10_row_12, genus10_row_13, genus10_row_14, genus10_row_15, genus10_row_16,
      genus10_row_17, genus10_row_18, genus10_row_19, genus10_row_20, genus10_row_21,
      genus10_row_22, genus10_row_23, genus10_row_24, genus10_row_25, genus10_row_26,
      genus10_row_27, genus10_row_28, genus10_row_29] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus10_ordered_5 (v : ℕ) (hs : 5 ≤ v) (ht : 5 + v ≤ 29) :
    -0.10 * Progression.W P 10 (5 + v - 1) ≤ Progression.G P 10 5 v ∧
    Progression.G P 10 5 v ≤ upper 10 * Progression.W P 10 (5 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 10) (by decide) (k := 5 + v - 1) (by omega)
  have hv : v ≤ 24 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus10_row_10, genus10_row_11, genus10_row_12, genus10_row_13,
      genus10_row_14, genus10_row_15, genus10_row_16, genus10_row_17, genus10_row_18,
      genus10_row_19, genus10_row_20, genus10_row_21, genus10_row_22, genus10_row_23,
      genus10_row_24, genus10_row_25, genus10_row_26, genus10_row_27, genus10_row_28,
      genus10_row_29] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus10_ordered_6 (v : ℕ) (hs : 6 ≤ v) (ht : 6 + v ≤ 29) :
    -0.10 * Progression.W P 10 (6 + v - 1) ≤ Progression.G P 10 6 v ∧
    Progression.G P 10 6 v ≤ upper 10 * Progression.W P 10 (6 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 10) (by decide) (k := 6 + v - 1) (by omega)
  have hv : v ≤ 23 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus10_row_12, genus10_row_13, genus10_row_14, genus10_row_15,
      genus10_row_16, genus10_row_17, genus10_row_18, genus10_row_19, genus10_row_20,
      genus10_row_21, genus10_row_22, genus10_row_23, genus10_row_24, genus10_row_25,
      genus10_row_26, genus10_row_27, genus10_row_28, genus10_row_29] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus10_ordered_7 (v : ℕ) (hs : 7 ≤ v) (ht : 7 + v ≤ 29) :
    -0.10 * Progression.W P 10 (7 + v - 1) ≤ Progression.G P 10 7 v ∧
    Progression.G P 10 7 v ≤ upper 10 * Progression.W P 10 (7 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 10) (by decide) (k := 7 + v - 1) (by omega)
  have hv : v ≤ 22 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus10_row_14, genus10_row_15, genus10_row_16, genus10_row_17,
      genus10_row_18, genus10_row_19, genus10_row_20, genus10_row_21, genus10_row_22,
      genus10_row_23, genus10_row_24, genus10_row_25, genus10_row_26, genus10_row_27,
      genus10_row_28, genus10_row_29] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus10_ordered_8 (v : ℕ) (hs : 8 ≤ v) (ht : 8 + v ≤ 29) :
    -0.10 * Progression.W P 10 (8 + v - 1) ≤ Progression.G P 10 8 v ∧
    Progression.G P 10 8 v ≤ upper 10 * Progression.W P 10 (8 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 10) (by decide) (k := 8 + v - 1) (by omega)
  have hv : v ≤ 21 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus10_row_16, genus10_row_17, genus10_row_18, genus10_row_19,
      genus10_row_20, genus10_row_21, genus10_row_22, genus10_row_23, genus10_row_24,
      genus10_row_25, genus10_row_26, genus10_row_27, genus10_row_28, genus10_row_29] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus10_ordered_9 (v : ℕ) (hs : 9 ≤ v) (ht : 9 + v ≤ 29) :
    -0.10 * Progression.W P 10 (9 + v - 1) ≤ Progression.G P 10 9 v ∧
    Progression.G P 10 9 v ≤ upper 10 * Progression.W P 10 (9 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 10) (by decide) (k := 9 + v - 1) (by omega)
  have hv : v ≤ 20 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus10_row_18, genus10_row_19, genus10_row_20, genus10_row_21,
      genus10_row_22, genus10_row_23, genus10_row_24, genus10_row_25, genus10_row_26,
      genus10_row_27, genus10_row_28, genus10_row_29] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus10_ordered_10 (v : ℕ) (hs : 10 ≤ v) (ht : 10 + v ≤ 29) :
    -0.10 * Progression.W P 10 (10 + v - 1) ≤ Progression.G P 10 10 v ∧
    Progression.G P 10 10 v ≤ upper 10 * Progression.W P 10 (10 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 10) (by decide) (k := 10 + v - 1) (by omega)
  have hv : v ≤ 19 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus10_row_20, genus10_row_21, genus10_row_22, genus10_row_23,
      genus10_row_24, genus10_row_25, genus10_row_26, genus10_row_27, genus10_row_28,
      genus10_row_29] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus10_ordered_11 (v : ℕ) (hs : 11 ≤ v) (ht : 11 + v ≤ 29) :
    -0.10 * Progression.W P 10 (11 + v - 1) ≤ Progression.G P 10 11 v ∧
    Progression.G P 10 11 v ≤ upper 10 * Progression.W P 10 (11 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 10) (by decide) (k := 11 + v - 1) (by omega)
  have hv : v ≤ 18 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus10_row_22, genus10_row_23, genus10_row_24, genus10_row_25,
      genus10_row_26, genus10_row_27, genus10_row_28, genus10_row_29] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus10_ordered_12 (v : ℕ) (hs : 12 ≤ v) (ht : 12 + v ≤ 29) :
    -0.10 * Progression.W P 10 (12 + v - 1) ≤ Progression.G P 10 12 v ∧
    Progression.G P 10 12 v ≤ upper 10 * Progression.W P 10 (12 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 10) (by decide) (k := 12 + v - 1) (by omega)
  have hv : v ≤ 17 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus10_row_24, genus10_row_25, genus10_row_26, genus10_row_27,
      genus10_row_28, genus10_row_29] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus10_ordered_13 (v : ℕ) (hs : 13 ≤ v) (ht : 13 + v ≤ 29) :
    -0.10 * Progression.W P 10 (13 + v - 1) ≤ Progression.G P 10 13 v ∧
    Progression.G P 10 13 v ≤ upper 10 * Progression.W P 10 (13 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 10) (by decide) (k := 13 + v - 1) (by omega)
  have hv : v ≤ 16 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus10_row_26, genus10_row_27, genus10_row_28, genus10_row_29] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus10_ordered_14 (v : ℕ) (hs : 14 ≤ v) (ht : 14 + v ≤ 29) :
    -0.10 * Progression.W P 10 (14 + v - 1) ≤ Progression.G P 10 14 v ∧
    Progression.G P 10 14 v ≤ upper 10 * Progression.W P 10 (14 + v - 1) := by
  have hw := Progression.W_nonneg P (g := 10) (by decide) (k := 14 + v - 1) (by omega)
  have hv : v ≤ 15 := by omega
  interval_cases v
  all_goals
    norm_num [upper, genus10_row_28, genus10_row_29] at hw ⊢
    constructor <;> linarith only [hw]

private theorem genus10_ordered (i v : ℕ) (hi : 2 ≤ i) (hs : i ≤ v) (ht : i + v ≤ 29) :
    -0.10 * Progression.W P 10 (i + v - 1) ≤ Progression.G P 10 i v ∧
    Progression.G P 10 i v ≤ upper 10 * Progression.W P 10 (i + v - 1) := by
  have hi' : i ≤ 14 := by omega
  interval_cases i
  · exact genus10_ordered_2 P v hs ht
  · exact genus10_ordered_3 P v hs ht
  · exact genus10_ordered_4 P v hs ht
  · exact genus10_ordered_5 P v hs ht
  · exact genus10_ordered_6 P v hs ht
  · exact genus10_ordered_7 P v hs ht
  · exact genus10_ordered_8 P v hs ht
  · exact genus10_ordered_9 P v hs ht
  · exact genus10_ordered_10 P v hs ht
  · exact genus10_ordered_11 P v hs ht
  · exact genus10_ordered_12 P v hs ht
  · exact genus10_ordered_13 P v hs ht
  · exact genus10_ordered_14 P v hs ht

theorem genus10_valid : Valid P 10 := by
  intro i v hi hv ht
  rcases le_total i v with h|h
  · exact genus10_ordered P i v hi h ht
  rw [G_symm,add_comm i v]
  exact genus10_ordered P v i hv h (by omega)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
