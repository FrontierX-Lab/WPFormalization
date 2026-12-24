import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortalRate
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSiteGrid
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDescentLaw

/-! A blocked descent on the finite labelled tree has a geometric tail.
This supplies the minimum-distance identity in the normalized finite snake. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory WP.V5.Brownian.BC
open scoped Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open Boltzmann Boltzmann.Width Boltzmann.Width.Shell

theorem single_site_rate : singleSiteRate := by
  let K : ℕ := 10 ^ 100
  have hK : 0 < K := by unfold K; positivity
  have hK' : 10 ^ 100 ≤ K := le_rfl
  obtain ⟨B, U, c, hU, hc, hc', he⟩ := lost_constants hK'
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (he.and (eventually_gt_atTop 0))
  intro A hA k hk
  obtain ⟨C, hC, hh⟩ := gate_remote_grid hK' hU hA hk B n₀
  obtain ⟨hr, hr'⟩ := upperRate_bounds hc hc'
  refine ⟨B, (2 + 8 * C) * (4 * C ^ 2), upperRate c, by positivity, hr, hr', ?_⟩
  filter_upwards [hh] with j hj
  filter_upwards [hj, eventually_gt_atTop 0] with N hN hN' g hg
  obtain ⟨n, s, hn, hs, hs', hgrid⟩ := hN
  obtain ⟨z, hsize, hx, hw⟩ := hgrid g hg
  obtain ⟨hdec, hn'⟩ := hn₀ n hn
  have hx' : 0 ≤ -z - s := le_trans (Int.natCast_nonneg _) hx
  exact (lost_window (remoteTrees A k j N B g) hK hn' hU hs rfl hw).trans
    ((hdec s (layerCount j) _ hs hx).trans
      (window_penalty hK hn' hs' hx' hN' hsize hC hc hc'))

theorem published_minimum : PublishedBrownianMinimumDistanceLaw :=
  published_minimum_of_single_site single_site_rate

theorem ae_published_projection_eq {φ : ℕ → ℕ} {μ : ProbabilityMeasure Boltzmann.Triple}
    (hφ : Tendsto φ atTop atTop) (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    projectedRoot =ᵐ[(μ.prod unitTimeLaw).toMeasure] readRoot := by
  have h := (published_minimum_iff_projected_le hφ hμ).mp published_minimum
  exact (h.and (ae_root_le_projected hφ hμ)).mono fun _ hh => le_antisymm hh.1 hh.2

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
