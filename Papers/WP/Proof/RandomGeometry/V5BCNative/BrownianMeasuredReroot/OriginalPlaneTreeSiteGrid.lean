import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSiteForest

/-! A common scale and center for every distant failure in each critical size window. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
open Filter Boltzmann Boltzmann.Width Boltzmann.Width.Flux

variable {A K k j N g i n B s d t : ℕ} {U z : ℤ}
    {y : Input n}

theorem gate_remote_grid {K A k : ℕ} {U : ℤ} (hK : 10 ^ 100 ≤ K) (hU : 5000000 ≤ U)
    (hA : 1 ≤ A) (hk : 1 ≤ k) (B n₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∃ n s : ℕ,
      n₀ ≤ n ∧ s ≤ K * n ∧ (s : ℝ) ≤ C * K * n * (3 / 4 : ℝ) ^ j ∧
      ∀ g ∈ gridSet A k j N, ∃ z : ℤ,
        let x := -z - s
        (N : ℝ) ≤ C * x ∧ (↑(K * (n * 32 ^ layerCount j)) : ℤ) ≤ x ∧
          ∀ m ∈ window N, ∀ q ∈ remoteTrees A k j N B g m,
            floorLabel (originalPlaneSpatialTree q) x ≤ 0 ∧
              ∃ hm : 0 < m, ∃ right : Bool, ∀ i < layerCount j,
                ¬Gate (originalPlaneLabelledTreeContour hm q).contour (2 * m) right z s
                  (64 * (K * (n * 32 ^ i))) B (z + s + U * ↑(K * (n * 32 ^ i))) := by
  have hK' : 0 < K := lt_of_lt_of_le (by norm_num) hK
  refine ⟨siteConstant A k, (siteConstants A hk).1, ?_⟩
  filter_upwards [site_small A K k U] with j hh
  filter_upwards [site_ready hA j B n₀] with N hw
  obtain ⟨h₁, h₂⟩ := hw.margin hA hK' hk hh
  refine ⟨siteScale j N, siteRadius A j N, hw.2.2.2, h₁, h₂, ?_⟩
  intro g hg
  obtain ⟨h₃, h₄⟩ := hw.hit hA hK' hk (by omega) hh hg
  refine ⟨-gridLevel A j N g, ?_, ?_, ?_⟩
  · simpa only [neg_neg] using h₃
  · simpa only [neg_neg, siteLimit] using h₄
  intro m hm q hq
  exact hw.forest hA hK' hk hU hh hm hq

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
