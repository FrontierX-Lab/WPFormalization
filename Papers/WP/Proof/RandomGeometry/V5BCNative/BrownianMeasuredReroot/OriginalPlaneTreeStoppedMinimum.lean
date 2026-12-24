import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeStoppedWindow
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeGridMinimum

/-! The remaining geometric implication may now use a separately stopped
test in each band. All ancestors before the stopping time lie above the
lower edge of that band. -/

noncomputable section
set_option autoImplicit false

open Filter WP.V5.Brownian.BC

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open Boltzmann

variable {A k j N : ℕ}

open _root_.Classical in
theorem grid_window_of_bounds {W : ℝ} (ha : 0 < A) (hn : 0 < N) (hj : k ≤ j)
    (hw : 0 ≤ W)
    (h : ∀ g ∈ gridSet A k j N, ∑ m ∈ window N, sizeMass m *
      treeFrequency (gridTrees A k j N g m) ≤ W) :
    ∑ m ∈ window N, sizeMass m * rayProbability m A k j ≤ 129 * (A : ℝ) ^ 2 * W := by
  let F := gridSet A k j N
  let S := gridTrees A k j N
  let U (m i : ℕ) := sizeMass m * treeFrequency (S i m)
  have ht : F.card ≤ 129 * A ^ 2 * 2 ^ j := by
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have hv : (F.card : ℝ) ≤ 129 * (A : ℝ) ^ 2 * 2 ^ j := by exact_mod_cast ht
  have hu (m : ℕ) (hmem : m ∈ window N) :
      sizeMass m * rayProbability m A k j ≤ (∑ i ∈ F, U m i) / 2 ^ j := by
    obtain _ | n := m
    · have hbad := (Finset.mem_Ico.mp hmem).1
      exact ((show 0 < N ^ 4 by positivity).not_ge hbad).elim
    unfold U rayProbability
    rw [← mul_div_assoc, ← Finset.mul_sum]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (raySum_le_grid F (fun i => S i (n + 1)) ?_) (by unfold sizeMass; positivity))
      (by positivity)
    intro x
    refine ⟨gridIndex A j N n x, ?_, ?_⟩
    · intro i hi he
      refine ⟨(gridIndex_mem ha hn hj hmem hi he).1, ?_⟩
      unfold S
      rw [gridTrees, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, x, i, rfl, hi, he, rfl⟩
    exact fun _ hi _ _ he _ hEq => (gridIndex_mem ha hn hj hmem hi he).2.injective hEq
  apply (Finset.sum_le_sum hu).trans
  rw [← Finset.sum_div, Finset.sum_comm]
  have hs := Finset.sum_le_sum (s := F) h
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  refine (div_le_div_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_right hv hw))
    (by positivity)).trans_eq ?_
  field_simp

theorem published_minimum_of_stopped
    (h : ∀ A : ℕ, 1 ≤ A → ∀ k : ℕ, 1 ≤ k →
      ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
        ∃ (B : ℤ) (Q : ℤ → Forest → Prop), 0 < B ∧
        (∀ y, 2 * B < y → y ≤ 2 * layer B (layerCount j) → ∀ n,
          restrictedTotal (Q y) n ≤ 2 - 12 * p / (y : ℝ) ^ 2) ∧
        ∀ g ∈ gridSet A k j N, 3 * layer B (layerCount j) ≤ 2 * gridLevel A j N g ∧
          ∀ m ∈ window N, ∀ t ∈ gridTrees A k j N g m,
            stopped Q B (layerCount j) (gridLevel A j N g) (originalPlaneSpatialTree t)) :
    PublishedBrownianMinimumDistanceLaw := by
  apply published_minimum_of_ray_windows
  intro A ha k hk
  obtain ⟨p, hp, hp', ht⟩ := h A ha k hk
  obtain ⟨hr, hr'⟩ := meshRate_bounds hp
  let M := 32 * (A : ℝ) * 2 ^ k
  refine ⟨129 * (A : ℝ) ^ 2 * (4 * M ^ 2), meshRate p, hr, hr', ?_⟩
  filter_upwards [ht, eventually_ge_atTop k] with j hj hj'
  filter_upwards [hj, eventually_gt_atTop 0] with N hN hn
  obtain ⟨B, Q, hB, hQ, hS⟩ := hN
  refine (grid_window_of_bounds (W := 4 * M ^ 2 * meshRate p ^ j / (N : ℝ) ^ 2)
    ha hn hj' (by positivity) ?_).trans_eq (by ring)
  intro g hg
  exact stopped_mesh_window _ Q hn hB hp hp' hQ (hS _ hg).1
    (Finset.mem_filter.mp hg).2 (hS _ hg).2

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
