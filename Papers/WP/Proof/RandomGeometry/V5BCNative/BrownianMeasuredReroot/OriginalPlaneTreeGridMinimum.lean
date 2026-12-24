import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeGridWindow
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeGridSites

/-! The tests are now on ordinary unmarked trees at prescribed integer
levels. All orientations and choices of marks can be discarded before
counting failed tests. -/

noncomputable section
set_option autoImplicit false

open Filter WP.V5.Brownian.BC

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open Boltzmann

variable {A k j N i n : ℕ} {x : Input n}

def gridSlope (j n : ℕ) (x : Input n) : ℝ :=
  graphD n x (readVertex n x 0) none / (2 ^ j + 1) / scale (n + 1)

def gridIndex (A j N n : ℕ) (x : Input n) : ℕ → ℕ :=
  indexAt (gridWidth A j N) (gridSlope j n x)

def gridLevel (A j N g : ℕ) : ℤ := siteAt (gridWidth A j N) g

def gridSet (A k j N : ℕ) : Finset ℕ :=
  (Finset.range (129 * A ^ 2 * 2 ^ j)).filter fun g =>
    (N : ℝ) ≤ 32 * A * 2 ^ k * ((gridLevel A j N g : ℝ) + 1)

open _root_.Classical in
def gridTrees (A k j N g : ℕ) : ∀ m, Finset (PlaneLabelledTree m)
  | 0 => ∅
  | n + 1 => Finset.univ.filter fun q =>
      ∃ (x : Input n) (i : ℕ), x.1.1 = q ∧ i < 2 ^ j ∧
        rayEvent A k j i n x ∧ gridIndex A j N n x i = g

theorem gridIndex_mem (ha : 0 < A) (hn : 0 < N) (hj : k ≤ j)
    (hm : n + 1 ∈ window N) (hi : i < 2 ^ j) (he : rayEvent A k j i n x) :
    gridIndex A j N n x i ∈ gridSet A k j N ∧ StrictMono (gridIndex A j N n x) := by
  obtain ⟨hl, _, _, a, _, ε, h₀, _, hε, h₁, h₂, _, h₃, _⟩ := he
  obtain ⟨hd₀, hd₁, _⟩ := ray_window h₀ hε h₁ h₂ h₃
  have hq := mesh_window (j := j) ha hn hm hd₀ hd₁
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (index_in_grid ha hn hi hq.1 hq.2),
    grid_site_lower ha hn hj hl hq.1⟩, index_strict (gridWidth_pos ha hn j) hq.1⟩

open _root_.Classical in
theorem gridWitness_of_sites {M c p : ℝ} (ha : 0 < A) (hn : 0 < N) (hj : k ≤ j)
    (hM : 129 * (A : ℝ) ^ 2 ≤ M)
    (h : ∀ g ∈ gridSet A k j N, BandBound (gridTrees A k j N g) N j M c p) :
    GridWitness A k j N M c p := by
  refine ⟨gridSet A k j N, gridTrees A k j N, ?_, h, ?_⟩
  · have ht : (gridSet A k j N).card ≤ 129 * A ^ 2 * 2 ^ j := by
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    exact le_trans (by exact_mod_cast ht) (mul_le_mul_of_nonneg_right hM (by positivity))
  intro n hm x
  refine ⟨gridIndex A j N n x, ?_, ?_⟩
  · intro i hi he
    refine ⟨(gridIndex_mem ha hn hj hm hi he).1, ?_⟩
    rw [gridTrees, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, x, i, rfl, hi, he, rfl⟩
  exact fun _ hi _ _ he _ hEq => (gridIndex_mem ha hn hj hm hi he).2.injective hEq

theorem published_minimum_of_grid_sites
    (h : ∀ A : ℕ, 1 ≤ A → ∀ k : ℕ, 1 ≤ k →
      ∃ M c p : ℝ, 129 * (A : ℝ) ^ 2 ≤ M ∧ 0 ≤ c ∧ c < 1 ∧ 0 < p ∧ p ≤ 1 ∧
      ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ g ∈ gridSet A k j N,
        BandBound (gridTrees A k j N g) N j M c p) : PublishedBrownianMinimumDistanceLaw := by
  apply published_minimum_of_grid
  intro A hA k hk
  obtain ⟨M, c, p, hM, hc, hc', hp, hp', h₀⟩ := h A hA k hk
  have ha : 0 < A := hA
  refine ⟨M, c, p, lt_of_lt_of_le (by positivity) hM, hc, hc', hp, hp', ?_⟩
  filter_upwards [h₀, eventually_ge_atTop k] with j hj hj'
  filter_upwards [hj, eventually_gt_atTop 0] with N hN hn
  exact gridWitness_of_sites ha hn hj' hM hN

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
