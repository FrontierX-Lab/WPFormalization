import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDescentCount
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeGridMinimum
import Batteries.Tactic.OpenPrivate

/-! Remove the uniform marks and count just the original trees that
admit a distant exceptional vertex at the given grid position. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open Boltzmann
open private empirical_sum from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeGridEmpirical
open private spatialVertexFintype pairNonempty from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRepointMarginals

attribute [local instance] spatialVertexFintype pairNonempty

open _root_.Classical in
def remoteTrees (A k j N B g : ℕ) : ∀ m, Finset (PlaneLabelledTree m)
  | 0 => ∅
  | n + 1 => Finset.univ.filter fun q =>
      ∃ (y : Input n) (i : ℕ), y.1.1 = q ∧ remoteFailure A k j B i n y ∧
        gridIndex A j N n y i = g

variable {n A k j B i N : ℕ} {y : Input n}

theorem remote_grid (ha : 0 < A) (hn : 0 < N) (hj : k ≤ j)
    (hm : n + 1 ∈ window N) (he : remoteFailure A k j B i n y) :
    gridIndex A j N n y i ∈ gridSet A k j N ∧ StrictMono (gridIndex A j N n y) := by
  classical
  obtain ⟨hd₀, hd₁, _, γ, _, hi⟩ := he
  obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
  have hi' : i < 2 ^ j := hr.trans_le (Nat.sub_le _ _)
  obtain ⟨hw, hq⟩ := mesh_window (j := j) ha hn hm hd₀ hd₁
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (index_in_grid ha hn hi' hw hq),
    grid_site_lower ha hn hj hl hw⟩, index_strict (gridWidth_pos ha hn _) hw⟩

theorem remoteCount_le (ha : 0 < A) (hn : 0 < N) (hj : k ≤ j)
    (hm : n + 1 ∈ window N) (B : ℕ) (y : Input n) :
    ((remoteIndices n y A k j B).card : ℝ) ≤
    ∑ g ∈ gridSet A k j N, {x : Input n | x.1.1 ∈ remoteTrees A k j N B g (n + 1)}.indicator
      (fun _ => (1 : ℝ)) y := by
  classical
  simp only [indicator]
  rw [Finset.sum_boole]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (gridIndex A j N n y)
  · intro i hi
    have ht := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨(remote_grid ha hn hj hm ht).1, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, i, rfl, ht, rfl⟩
  intro i hi _ _ he
  exact (remote_grid ha hn hj hm (Finset.mem_filter.mp hi).2).2.injective he

theorem descent_probability_count (ha : 0 < A) (hn : 0 < N) (hj : k ≤ j)
    (hm : n + 1 ∈ window N) (B : ℕ) {τ : ℝ} (hτ : 3 / 2 ≤ τ) :
    τ ^ j * descentProbability (n + 1) A k j B (5 * τ ^ j) ≤
      ∑ g ∈ gridSet A k j N, treeFrequency (remoteTrees A k j N B g (n + 1)) := by
  classical
  let S := {x : Input n | ¬descentMesh n x A k j B (5 * τ ^ j)}
  let D (g : ℕ) := {x : Input n | x.1.1 ∈ remoteTrees A k j N B g (n + 1)}
  have hh : empirical n S = (∑ y : Input n, S.indicator (fun _ => (1 : ℝ)) y) /
      Nat.card (Input n) := by
    simpa using empirical_sum n ({0} : Finset ℕ) (fun _ => S)
  have hf (g : ℕ) : treeFrequency (remoteTrees A k j N B g (n + 1)) =
      empirical n (D g) := (tree_fraction _ _).symm
  simp only [hf]
  change τ ^ j * empirical n S ≤ _
  rw [hh, empirical_sum, ← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro y _
  refine le_trans ?_ (remoteCount_le ha hn hj hm B y)
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy, mul_one]
    exact failure_budget n y hτ hy
  rw [indicator_of_notMem hy, mul_zero]
  exact Nat.cast_nonneg _

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
