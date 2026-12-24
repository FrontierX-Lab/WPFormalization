import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeGridScale

/-! Assign a mesh vertex to the next integer test level of a common grid.
The assignment depends only on the tree depth and the critical size window. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open Boltzmann

variable {A k j N i : ℕ} {q w : ℝ}

def indexAt (w q : ℝ) (i : ℕ) := ⌊((i : ℝ) + 1) * q / w⌋₊

def siteAt (w : ℝ) (g : ℕ) : ℤ := ⌊((g : ℝ) + 1) * w⌋₊

private theorem index_bounds (hw : 0 < w) (hq : w ≤ q) (i : ℕ) :
    (indexAt w q i : ℝ) * w ≤ (i + 1) * q ∧
    ((i : ℝ) + 1) * q < ((indexAt w q i : ℝ) + 1) * w := by
  have hq' := hw.trans_le hq
  exact ⟨(le_div_iff₀ hw).mp (Nat.floor_le (by positivity)),
    (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)⟩

theorem index_strict (hw : 0 < w) (hq : w ≤ q) : StrictMono (indexAt w q) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h₁ := (index_bounds hw hq i).1
  have h₃ := (index_bounds hw hq (i + 1)).2
  by_contra! h
  have h₄ := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr h) hw.le
  push_cast at h₃
  linarith only [h₁, h₃, h₄, hq, hw]

theorem site_bounds (hw : 0 < w) (hq : w ≤ q) (i : ℕ) :
    ((i : ℝ) + 1) * q ≤ (siteAt w (indexAt w q i) : ℝ) + 1 ∧
    (siteAt w (indexAt w q i) : ℝ) ≤ ((i : ℝ) + 1) * q + w := by
  obtain ⟨h₁, h₂⟩ := index_bounds hw hq i
  unfold siteAt
  rw [Int.cast_natCast]
  exact ⟨(h₂.trans (Nat.lt_floor_add_one _)).le, (Nat.floor_le (by positivity)).trans
    (by linarith only [h₁])⟩

theorem index_in_grid (ha : 0 < A) (hn : 0 < N) (hi : i < 2 ^ j)
    (hw : gridWidth A j N ≤ q) (hq : q ≤ 4 * A * N / 2 ^ j) :
    indexAt (gridWidth A j N) q i < 129 * A ^ 2 * 2 ^ j := by
  have hi' : (i : ℝ) + 1 ≤ 2 ^ j := by exact_mod_cast hi
  have h₁ := (index_bounds (gridWidth_pos ha hn j) hw i).1
  have h₂ := mul_le_mul hi' hq ((gridWidth_pos ha hn _).le.trans hw) (by positivity)
  rw [mul_div_cancel₀ _ (by positivity)] at h₂
  have h₃ := h₁.trans h₂
  let g := indexAt (gridWidth A j N) q i
  have h₄ : (g : ℝ) ≤ 128 * A ^ 2 * 2 ^ j := by
    change (g : ℝ) * ((N : ℝ) / (32 * A * 2 ^ j)) ≤ _ at h₃
    field_simp at h₃
    linarith only [h₃]
  have h₅ : (g : ℝ) < 129 * A ^ 2 * 2 ^ j := by
    linarith only [h₄, (show 0 < (A : ℝ) ^ 2 * 2 ^ j by positivity)]
  exact_mod_cast h₅

theorem grid_site_lower (ha : 0 < A) (hn : 0 < N) (hjk : k ≤ j)
    (hi : 2 ^ (j - k) ≤ i) (hw : gridWidth A j N ≤ q) :
    (N : ℝ) ≤ 32 * A * 2 ^ k *
      ((siteAt (gridWidth A j N) (indexAt (gridWidth A j N) q i) : ℝ) + 1) := by
  have h₁ : (2 : ℝ) ^ (j - k) ≤ i + 1 := by
    exact (show (2 : ℝ) ^ (j - k) ≤ i by exact_mod_cast hi).trans (by linarith)
  have h₂ := gridWidth_pos ha hn j
  have h₃ := (mul_le_mul h₁ hw h₂.le (by positivity)).trans (site_bounds h₂ hw i).1
  apply le_trans _ (mul_le_mul_of_nonneg_left h₃ (by positivity))
  unfold gridWidth
  rw [← mul_assoc, mul_assoc (32 * (A : ℝ)), ← pow_add,
    Nat.add_sub_of_le hjk, mul_div_cancel₀ _ (by positivity)]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
