import Papers.WP.Proof.Local.CoreCover.KleinCoreExterior
import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.IdealChordOrientation

/-! Overlap of two actual convex hull interiors yields a strictly alternating
quadruple on their ideal boundaries. -/

noncomputable section
set_option autoImplicit false

open Set Metric
open scoped UpperHalfPlane

namespace WP.V5.Local.CoreCover

open WP.Geometry.EuclideanConvexFan

private theorem norm_one_of_ideal {W : Set ℍ} {z : ℂ} (hz : z ∈ kleinIdealEndpoints W) : ‖z‖ = 1 := by
  simpa only [mem_sphere, dist_zero_right] using hz.2

private theorem ideal_alternation_of_endpoint_difference (W V : Set ℍ)
    {c z : ℂ} (hc : c ∈ interior (closedIdealHull W)) (hcN : ‖c‖ < 1)
    (hcV : c ∈ closedIdealHull V) (hz : z ∈ kleinIdealEndpoints V) (hzW : z ∉ kleinIdealEndpoints W) :
    ∃ a ∈ kleinIdealEndpoints W, ∃ b ∈ kleinIdealEndpoints W,
    ∃ u ∈ kleinIdealEndpoints V, ∃ v ∈ kleinIdealEndpoints V,
      orient a b u * orient a b v < 0 := by
  have hOutside : z ∉ closedIdealHull W := fun h =>
    hzW ((closedIdealHull_inter_sphere_eq_ideal W) ▸ (show z ∈ closedIdealHull W ∩ sphere (0 : ℂ) 1 from ⟨h,hz.2⟩))
  obtain ⟨f,a,b,ha,hb,hab,_,haF,hbF,hcNeg,hPos,_⟩ :=
    ideal_point_outside_hull_has_supporting_chord W hc hcN hOutside (norm_one_of_ideal hz)
  obtain ⟨v, hv, hvNeg⟩ : ∃ v ∈ kleinIdealEndpoints V, f v < 0 := by
    by_contra! h
    let T := f ⁻¹' Ici (0 : ℝ)
    have hT : Convex ℝ T := (convex_Ici 0).affine_preimage f.toAffineMap
    have hClose : IsClosed T := isClosed_Ici.preimage f.continuous
    have hSub : closedIdealHull V ⊆ T :=
      closure_minimal (convexHull_min h hT) hClose
    exact hcNeg.not_ge (hSub hcV)
  exact ⟨a,ha,b,hb,z,hz,v,hv,idealChordOrient_product_neg_of_affine hab f haF hbF hPos hvNeg⟩

/-- Two ideal hulls overlapping in the open disk have strict alternation,
including the possible common ideal boundary. -/
theorem ideal_alternation_of_intersecting_hull_interiors (W V : Set ℍ)
    {c : ℂ} (hcW : c ∈ interior (closedIdealHull W)) (hcV : c ∈ interior (closedIdealHull V))
    (hcN : ‖c‖ < 1)
    (hFour : ∃ a ∈ kleinIdealEndpoints W, ∃ b ∈ kleinIdealEndpoints W,
      ∃ u ∈ kleinIdealEndpoints W, ∃ v ∈ kleinIdealEndpoints W,
      a ≠ b ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧ u ≠ v) :
    (∃ a ∈ kleinIdealEndpoints W, ∃ b ∈ kleinIdealEndpoints W,
      ∃ u ∈ kleinIdealEndpoints V, ∃ v ∈ kleinIdealEndpoints V,
        orient a b u * orient a b v < 0) ∨
    (∃ a ∈ kleinIdealEndpoints V, ∃ b ∈ kleinIdealEndpoints V,
      ∃ u ∈ kleinIdealEndpoints W, ∃ v ∈ kleinIdealEndpoints W,
        orient a b u * orient a b v < 0) := by
  classical
  by_cases hVW : kleinIdealEndpoints V ⊆ kleinIdealEndpoints W
  · by_cases hWV : kleinIdealEndpoints W ⊆ kleinIdealEndpoints V
    · obtain ⟨a,ha,b,hb,u,hu,v,hv,hab,hau,hav,hbu,hbv,huv⟩ := hFour
      rcases ideal_four_points_alternate (norm_one_of_ideal ha) (norm_one_of_ideal hb)
        (norm_one_of_ideal hu) (norm_one_of_ideal hv) hab hau hav hbu hbv huv with h | h | h
      · exact Or.inl ⟨a,ha,b,hb,u,hWV hu,v,hWV hv,h⟩
      · exact Or.inl ⟨b,hb,u,hu,a,hWV ha,v,hWV hv,h⟩
      · exact Or.inl ⟨u,hu,a,ha,b,hWV hb,v,hWV hv,h⟩
    · obtain ⟨z, hzW, hzV⟩ := Set.not_subset.mp hWV
      exact Or.inr (ideal_alternation_of_endpoint_difference V W hcV hcN (interior_subset hcW) hzW hzV)
  · obtain ⟨z, hzV, hzW⟩ := Set.not_subset.mp hVW
    exact Or.inl (ideal_alternation_of_endpoint_difference W V hcW hcN (interior_subset hcV) hzV hzW)

end WP.V5.Local.CoreCover
