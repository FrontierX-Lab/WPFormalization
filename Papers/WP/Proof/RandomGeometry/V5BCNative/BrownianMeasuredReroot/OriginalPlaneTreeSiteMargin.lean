import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSiteThreshold

/-! The tested layers fit above the centered target and start beyond the rounding error. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
open Filter Boltzmann Boltzmann.Width Boltzmann.Width.Flux

variable {A K k j N g i n B s d t : ℕ} {U z : ℤ}
    {y : Input n}

theorem SiteReady.margin {n₀ : ℕ} (h : SiteReady A j N B n₀)
    (hA : 0 < A) (hK : 0 < K) (hk : 1 ≤ k) (hh : MeshSmall A K k U j) :
    siteRadius A j N ≤ K * siteScale j N ∧
      (siteRadius A j N : ℝ) ≤ siteConstant A k * K * siteScale j N * (3 / 4 : ℝ) ^ j := by
  have h₁ := radius_scale hA hK h.width h.2.2.1
  have h₂ := (siteConstants A hk).2.1
  refine ⟨?_, h₁.trans (by gcongr)⟩
  have h₃ := mul_le_mul_of_nonneg_right hh.1
    (show 0 ≤ (K : ℝ) * siteScale j N by positivity)
  have he : (siteRadius A j N : ℝ) ≤ K * (siteScale j N : ℝ) := by
    linarith only [h₁, h₃]
  exact_mod_cast he

theorem layer_limits (K n : ℕ) (hi : i < layerCount j) :
    K * n ≤ K * (n * 32 ^ i) ∧ K * (n * 32 ^ i) ≤ siteLimit K n j :=
  ⟨Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right n (by positivity)),
    siteLimit_mono K n hi.le⟩

theorem radius_limit (K n j : ℕ) : K * n ≤ siteLimit K n j := by
  unfold siteLimit
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right n (by positivity))

theorem SiteReady.hit {n₀ : ℕ} (h : SiteReady A j N B n₀)
    (hA : 0 < A) (hK : 0 < K) (hk : 1 ≤ k) (hU : 0 < U)
    (hh : MeshSmall A K k U j) (hg : g ∈ gridSet A k j N) :
    let x := gridLevel A j N g - siteRadius A j N
    (N : ℝ) ≤ siteConstant A k * x ∧ (siteLimit K (siteScale j N) j : ℤ) ≤ x := by
  have ht := (h.margin hA hK hk hh).1.trans (radius_limit K (siteScale j N) j)
  exact site_index hA hg (h.limit hK) ht (hh.bounds hA hU N).1 (siteConstants A hk).2.2

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
