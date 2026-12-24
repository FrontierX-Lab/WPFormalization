import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeAscentSpan

/-! A grid tree without a protected placement has exponentially small
critical mass. The bound holds uniformly in the level of the grid. -/

noncomputable section
set_option autoImplicit false

open Filter

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open Boltzmann Boltzmann.Width

variable {A k j N g K m : ℕ}

def placed (K A j N g : ℕ) (q : PlaneLabelledTree m) : Prop :=
  ∃ hm : 0 < m, ∃ i < layerCount j,
    Placement (Width.shifted (originalPlaneLabelledTreeContour hm q).contour
      (gridLevel A j N g)) (2 * m) K (layer (firstBand j N) i)

open _root_.Classical in
def unplacedGrid (K A k j N g m : ℕ) : Finset (PlaneLabelledTree m) :=
  (gridTrees A k j N g m).filter fun q => ¬placed K A j N g q

open _root_.Classical in
def placedGrid (K A k j N g m : ℕ) : Finset (PlaneLabelledTree m) :=
  (gridTrees A k j N g m).filter (placed K A j N g)

open _root_.Classical in
theorem placed_split (K A k j N g m : ℕ) :
    treeFrequency (gridTrees A k j N g m) =
      treeFrequency (placedGrid K A k j N g m) + treeFrequency (unplacedGrid K A k j N g m) := by
  unfold treeFrequency placedGrid unplacedGrid
  rw [← add_div, ← Nat.cast_add, Finset.card_filter_add_card_filter_not]

open _root_.Classical in
theorem unplaced_stopped (ha : 0 < A) (hn : 0 < N) (hB : 0 < firstBand j N)
    (hm : m ∈ window N) {q : PlaneLabelledTree m} (hq : q ∈ unplacedGrid K A k j N g m) :
    stopped (failure K) (firstBand j N) (layerCount j) (gridLevel A j N g)
      (originalPlaneSpatialTree q) := by
  obtain ⟨ht, hu⟩ := Finset.mem_filter.mp hq
  cases m with
  | zero => rw [gridTrees] at ht; exact (Finset.notMem_empty _ ht).elim
  | succ n =>
    rw [gridTrees, Finset.mem_filter] at ht
    obtain ⟨_, x, i, rfl, _, he, rfl⟩ := ht
    refine minimum_no_place (Nat.succ_pos n) _ _ hB (grid_reached ha hn hm he) ?_
    exact fun l hl hp => hu ⟨Nat.succ_pos n, l, hl, hp⟩

theorem unplaced_bound (hK : 10 ^ 100 ≤ K) (ha : 0 < A) (k : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ g ∈ gridSet A k j N,
      ∑ m ∈ window N, sizeMass m * treeFrequency (unplacedGrid K A k j N g m) ≤
        4 * (32 * (A : ℝ) * 2 ^ k) ^ 2 * meshRate (testPower K) ^ j / (N : ℝ) ^ 2 := by
  filter_upwards [band_in_grid A k ha] with j hj
  filter_upwards [hj, firstBand_large j (2 * K), eventually_gt_atTop 0] with N hN hB hn
  have hb : 0 < firstBand j N := by omega
  intro g hg
  obtain ⟨hp, hp'⟩ := testPower_bounds K
  refine stopped_mesh_window _ (failure K) hn hb hp hp' ?_ (hN _ hg)
    (Finset.mem_filter.mp hg).2 (fun _ hm _ hq => unplaced_stopped ha hn hb hm hq)
  intro y hy _
  exact failure_cost hK (by omega)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
