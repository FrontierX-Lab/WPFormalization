import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeStoppedGain

/-! Transfer the stopped estimates on forests to uniform labelled trees.
The number of tested bands grows linearly in the mesh exponent. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

variable {B x : ℤ} {p : ℝ} {k : ℕ}

def layerCount (j : ℕ) : ℕ := j / 64 + 1

def meshRate (p : ℝ) : ℝ := layerRate p ^ (1 / 64 : ℝ)

theorem meshRate_bounds (hp : 0 < p) : 0 ≤ meshRate p ∧ meshRate p < 1 := by
  obtain ⟨h₀, h₁⟩ := layerRate_bounds hp
  exact ⟨Real.rpow_nonneg h₀.le _, Real.rpow_lt_one h₀.le h₁ (by norm_num)⟩

theorem layer_to_mesh (hp : 0 < p) (j : ℕ) :
    layerRate p ^ layerCount j ≤ meshRate p ^ j := by
  obtain ⟨h₀, h₁⟩ := layerRate_bounds hp
  rw [meshRate, ← Real.rpow_mul_natCast h₀.le, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_ge h₀ h₁.le
  have ht : j ≤ layerCount j * 64 := by unfold layerCount; omega
  have hv : (j : ℝ) ≤ (layerCount j : ℝ) * 64 := by exact_mod_cast ht
  linarith

theorem stopped_window (S : ∀ n, Finset (PlaneLabelledTree n)) (C : Finset ℕ)
    (Q : ℤ → Forest → Prop) (hB : 0 < B) (hp : 0 < p) (hp' : p ≤ 1)
    (hQ : ∀ i < k, ∀ y, 2 * layer B i < y → y ≤ 4 * layer B i → ∀ n,
      restrictedTotal (Q y) n ≤ 2 - 12 * p / (y : ℝ) ^ 2)
    (hx : 3 * layer B k ≤ 2 * x)
    (hS : ∀ m ∈ C, ∀ t ∈ S m, stopped Q B k x (originalPlaneSpatialTree t)) :
    ∑ m ∈ C, sizeMass m * treeFrequency (S m) ≤ layerRate p ^ k * hitMass x := by
  rw [tree_window S C _ hS]
  let F := (C.sigma S).image originalForest
  let n := F.sup BinaryTree.numNodes + 1
  have h : F ⊆ trees n := by
    intro t ht
    exact mem_trees (Nat.lt_succ_of_le (Finset.le_sup (f := BinaryTree.numNodes) ht))
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg h (fun t _ _ => marked_nonneg _ t)) ?_
  exact stopped_decay Q hB hp hp' hQ n hx

theorem stopped_mesh_window (S : ∀ n, Finset (PlaneLabelledTree n)) (Q : ℤ → Forest → Prop)
    {j N : ℕ} {M : ℝ} (hN : 0 < N) (hB : 0 < B) (hp : 0 < p) (hp' : p ≤ 1)
    (hQ : ∀ y, 2 * B < y → y ≤ 2 * layer B (layerCount j) → ∀ n,
      restrictedTotal (Q y) n ≤ 2 - 12 * p / (y : ℝ) ^ 2)
    (hx : 3 * layer B (layerCount j) ≤ 2 * x) (hs : (N : ℝ) ≤ M * (x + 1))
    (hS : ∀ m ∈ window N, ∀ t ∈ S m, stopped Q B (layerCount j) x (originalPlaneSpatialTree t)) :
    ∑ m ∈ window N, sizeMass m * treeFrequency (S m) ≤
      4 * M ^ 2 * meshRate p ^ j / (N : ℝ) ^ 2 := by
  have hh (i : ℕ) (hi : i < layerCount j) (y : ℤ)
      (hl : 2 * layer B i < y) (hu : y ≤ 4 * layer B i) :=
    hQ y (by
      have ht := layer_mono hB (Nat.zero_le i)
      simp only [layer, pow_zero, mul_one] at ht
      unfold layer at hl
      omega) (by
      have ht := layer_mono hB (show i + 1 ≤ layerCount j from hi)
      rw [layer_succ] at ht
      omega)
  have hx' : 0 ≤ x := by have := layer_pos hB (layerCount j); omega
  refine (stopped_window S _ Q hB hp hp' hh hx hS).trans ?_
  have hr := (meshRate_bounds hp).1
  exact (mul_le_mul (layer_to_mesh hp j) (hit_window hx' hN hs) (hit_nonneg _)
    (by positivity)).trans_eq (by ring)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
