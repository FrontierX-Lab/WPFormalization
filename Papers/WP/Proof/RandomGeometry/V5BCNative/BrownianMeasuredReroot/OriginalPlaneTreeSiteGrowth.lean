import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSiteMargin

/-! Distant marks avoid all tested bands and the tree reaches the common target. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
open Filter Boltzmann Boltzmann.Width Boltzmann.Width.Flux

variable {A K k j N g i n B s d t : ℕ} {U z : ℤ}
    {y : Input n}

theorem SiteReady.distant {n₀ : ℕ} (h : SiteReady A j N B n₀)
    (hA : 0 < A) (hK : 0 < K) (hk : 1 ≤ k) (hU : 5000000 ≤ U)
    (hh : MeshSmall A K k U j) (hm : n + 1 ∈ window N)
    (hf : remoteFailure A k j B i n y) (hg : gridIndex A j N n y i = g)
    (ht : t < layerCount j) :
    let c := originalPlaneLabelledTreeContour (Nat.succ_pos n) y.1.1
    let z := -gridLevel A j N g
    let x := K * (siteScale j N * 32 ^ t)
    siteRadius A j N + 2 ≤ 64 * x ∧
      (c.contour.pointedLabel y.2.1 < z - 8 * (↑(64 * x : ℕ) : ℤ) ∨
        z + siteRadius A j N + U * x < c.contour.pointedLabel y.2.1) := by
  obtain ⟨h₁, h₂⟩ := layer_limits K (siteScale j N) ht
  have h₃ := (h.margin hA hK hk hh).1.trans h₁
  have h₄ : 1 ≤ K * siteScale j N := Nat.mul_pos hK h.first
  have h₅ : 4 * (U : ℝ) * (K * (siteScale j N * 32 ^ t) : ℕ) ≤
      4 * (U : ℝ) * siteLimit K (siteScale j N) j :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₂)
      (by have : 0 < U := by omega
          positivity)
  have hv : siteRadius A j N + 2 ≤ 64 * (K * (siteScale j N * 32 ^ t)) := by omega
  exact ⟨hv, site_distant hA h.1 hm hf hg h.width hU h₃
    (h₅.trans (hh.bounds hA (by omega) N).2)⟩

theorem remote_hits (hA : 0 < A) (hN : 0 < N) (hm : n + 1 ∈ window N)
    (hf : remoteFailure A k j B i n y) (hg : gridIndex A j N n y i = g)
    (hW : 1 ≤ gridWidth A j N) :
    floorLabel (originalPlaneSpatialTree y.1.1) (gridLevel A j N g - siteRadius A j N) ≤ 0 := by
  have ht := site_rounded hA hN hm hf hg hW i (Finset.mem_Icc.mpr (by omega))
  obtain ⟨_, _, _, _, _, hi⟩ := hf
  classical
  have hi' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2.trans_le (Nat.sub_le _ _)
  have hs := atDepth_le (rootSteps n y) j i (by omega)
  have hh := floor_le_minimum (Nat.succ_pos n) y.1.1
  have he := depth_min n y
  have hq := abs_lt.mp ht
  rw [← zero_add (gridLevel A j N g - siteRadius A j N), floor_shift]
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
