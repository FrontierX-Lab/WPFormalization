import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSiteBalance

/-! The deepest tested scale grows more slowly than the allowed remote distance. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
open Filter Boltzmann Boltzmann.Width Boltzmann.Width.Flux

variable {A K k j N g i n B s d t : ℕ} {U z : ℤ}
    {y : Input n}

def siteScale (j N : ℕ) : ℕ := ⌊(N : ℝ) * (2 / 3 : ℝ) ^ j⌋₊

def siteLimit (K n j : ℕ) : ℕ := K * (n * 32 ^ layerCount j)

theorem site_layer_growth (j : ℕ) :
    (32 : ℝ) ^ layerCount j ≤ 32 * (11 / 10 : ℝ) ^ j := by
  rw [layerCount, pow_succ, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ((11 / 10 : ℝ) ^ 64) ^ (j / 64) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem site_scale_bound (K N j : ℕ) :
    (siteLimit K (siteScale j N) j : ℝ) ≤
      32 * K * N * (11 / 15 : ℝ) ^ j := by
  have hs : (siteScale j N : ℝ) ≤ (N : ℝ) * (2 / 3 : ℝ) ^ j :=
    Nat.floor_le (by positivity)
  unfold siteLimit
  push_cast
  calc
    _ ≤ (K : ℝ) * (N * (2 / 3 : ℝ) ^ j * (32 * (11 / 10 : ℝ) ^ j)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hs (site_layer_growth j) (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      rw [show (11 / 15 : ℝ) = 2 / 3 * (11 / 10) by norm_num, mul_pow]
      ring

theorem siteLimit_mono (K n : ℕ) (hi : i ≤ layerCount j) :
    K * (n * 32 ^ i) ≤ siteLimit K n j := by
  unfold siteLimit
  exact Nat.mul_le_mul_left K (Nat.mul_le_mul_left n (pow_le_pow_right₀ (by decide) hi))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
