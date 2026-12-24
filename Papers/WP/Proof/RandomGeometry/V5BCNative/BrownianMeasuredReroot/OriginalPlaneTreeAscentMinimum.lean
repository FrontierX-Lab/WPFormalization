import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeAscentCost

/-! Only the exceptional trees which have an actual placement in the
required range remain in the estimate of the limiting metric. -/

noncomputable section
set_option autoImplicit false

open Filter WP.V5.Brownian.BC

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open Boltzmann Boltzmann.Width

variable {A k j N g K : ℕ}

theorem grid_placement_split (K A k j N g : ℕ) :
    ∑ m ∈ window N, sizeMass m * treeFrequency (gridTrees A k j N g m) =
      ∑ m ∈ window N, sizeMass m * treeFrequency (placedGrid K A k j N g m) +
      ∑ m ∈ window N, sizeMass m * treeFrequency (unplacedGrid K A k j N g m) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [placed_split K A k j N g m, mul_add]

theorem published_minimum_of_placements (hK : 10 ^ 100 ≤ K)
    (h : ∀ A : ℕ, 1 ≤ A → ∀ k : ℕ, 1 ≤ k →
      ∃ M r : ℝ, 0 ≤ M ∧ 0 ≤ r ∧ r < 1 ∧
        ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ g ∈ gridSet A k j N,
          ∑ m ∈ window N, sizeMass m * treeFrequency (placedGrid K A k j N g m) ≤
            M * r ^ j / (N : ℝ) ^ 2) : PublishedBrownianMinimumDistanceLaw := by
  apply published_minimum_of_ray_windows
  intro A ha k hk
  obtain ⟨M, r, hm, hr, hr', ht⟩ := h A ha k hk
  let u := meshRate (testPower K)
  let c := max r u
  let D := 4 * (32 * (A : ℝ) * 2 ^ k) ^ 2
  obtain ⟨hu, hu'⟩ := meshRate_bounds (testPower_bounds K).1
  have hc : 0 ≤ c := hr.trans (le_max_left _ _)
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨129 * (A : ℝ) ^ 2 * (M + D), c, hc, max_lt hr' hu', ?_⟩
  filter_upwards [ht, unplaced_bound hK ha k, eventually_ge_atTop k] with j hj hj' hk'
  filter_upwards [hj, hj', eventually_gt_atTop 0] with N hN hN' hn
  refine (grid_window_of_bounds (W := (M + D) * c ^ j / (N : ℝ) ^ 2)
    ha hn hk' (by positivity) ?_).trans_eq (by ring)
  intro g hg
  rw [grid_placement_split K]
  refine (add_le_add (hN g hg) (hN' g hg)).trans ?_
  rw [← add_div, add_mul]
  exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr (le_max_left _ _) _) hm) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hu (le_max_right _ _) _) hd)) (sq_nonneg _)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
