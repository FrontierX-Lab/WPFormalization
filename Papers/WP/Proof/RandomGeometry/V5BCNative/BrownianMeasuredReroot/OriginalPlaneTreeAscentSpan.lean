import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeAscentGrid

/-! Choose the integer bands strictly between the return cutoff and the
minimum length of the arm. The common grid is much farther from the root. -/

noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open Boltzmann

def firstBand (j N : ℕ) : ℤ := ⌊(N : ℝ) * (17 / 25) ^ j⌋

theorem firstBand_large (j : ℕ) (M : ℤ) :
    ∀ᶠ N : ℕ in atTop, M ≤ firstBand j N := by
  have hh : Tendsto (fun n : ℕ => (n : ℝ) * (17 / 25) ^ j) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  filter_upwards [hh.eventually (eventually_ge_atTop (M : ℝ))] with n hn
  exact Int.le_floor.mpr hn

theorem upperBand (j N : ℕ) :
    (layer (firstBand j N) (layerCount j) : ℝ) ≤ 2 * N * (18 / 25 : ℝ) ^ j := by
  have h₀ : (2 : ℝ) ≤ (33 / 32 : ℝ) ^ 64 := by norm_num
  have h₁ : (2 : ℝ) ^ (j / 64) ≤ (33 / 32 : ℝ) ^ j := by
    apply (pow_le_pow_left₀ (by norm_num) h₀ _).trans
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h₂ := Int.floor_le ((N : ℝ) * (17 / 25) ^ j)
  have h₃ : ((17 / 25 : ℝ) * (33 / 32)) ^ j ≤ (18 / 25 : ℝ) ^ j :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) j
  rw [layer, layerCount, firstBand, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, pow_succ]
  refine (mul_le_mul h₂ (mul_le_mul_of_nonneg_right h₁ (by norm_num))
    (by positivity) (by positivity)).trans ?_
  rw [mul_pow] at h₃
  linarith only [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) N)]

theorem band_in_grid (A k : ℕ) (ha : 0 < A) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ g ∈ gridSet A k j N,
      3 * layer (firstBand j N) (layerCount j) ≤ 2 * gridLevel A j N g := by
  let M := 32 * (A : ℝ) * 2 ^ k
  have hm : 0 < M := by unfold M; positivity
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (18 / 25 : ℝ) by norm_num) (by norm_num)
  have hw : ∀ᶠ j : ℕ in atTop, (18 / 25 : ℝ) ^ j < 1 / (6 * M) :=
    ht.eventually (gt_mem_nhds (by positivity))
  have hn : ∀ᶠ N : ℕ in atTop, 2 * M ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hw] with j hj
  filter_upwards [hn] with N hN
  intro g hg
  have h₁ : (N : ℝ) ≤ M * ((gridLevel A j N g : ℝ) + 1) :=
    (Finset.mem_filter.mp hg).2
  have h₂ := mul_le_mul_of_nonneg_left (upperBand j N) hm.le
  have h₃ := mul_le_mul_of_nonneg_left
    ((lt_div_iff₀ (by positivity)).mp hj).le (Nat.cast_nonneg (α := ℝ) N)
  have h₄ : 3 * (layer (firstBand j N) (layerCount j) : ℝ) ≤ 2 * gridLevel A j N g := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [h₁, h₂, h₃, hN]
  exact_mod_cast h₄

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
