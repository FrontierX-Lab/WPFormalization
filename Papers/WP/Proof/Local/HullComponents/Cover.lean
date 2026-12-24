import Papers.WP.Proof.Local.HullComponents.Move

noncomputable section
set_option autoImplicit false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.HullComponents
open WP.V5.Local.GraphOrbits WP.V5.Local.ClusterHulls
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- The full preimage of the real projected hull interior is exactly the
union of the hull interiors of ALL true lift components. Both directions
are derived from actual source fibers, common component deck transport and
proved component-choice independence. No full-support assignment is a field. -/
theorem projected_hull_preimage_eq_union (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (F : Finset B.curves.Primitive) (hConnected : IsPreconnected (carrier B F))
    (c : ConnectedComponents (B.surface.project ⁻¹' carrier B F)) :
    B.surface.project ⁻¹' (B.surface.project '' interior (closedGeodesicHull (liftedCarrierComponent B F c)))=
      ⋃ d : ConnectedComponents (B.surface.project ⁻¹' carrier B F),
        interior (closedGeodesicHull (liftedCarrierComponent B F d)) := by
  ext x
  constructor
  · rintro ⟨y,hy,hyx⟩
    obtain ⟨g,hg⟩ := (B.surface.fibers y (hc ▸ mem_univ y) x (hc ▸ mem_univ x)).mp hyx
    obtain ⟨d,hd⟩ := deck_move_component B hc F c g
    refine mem_iUnion.mpr ⟨d,?_⟩
    rw [←hd,hull_interior_image]
    exact ⟨y,hy,hg⟩
  · intro hx
    obtain ⟨d,hxd⟩ := mem_iUnion.mp hx
    have hp : B.surface.project x ∈ B.surface.project ''
        interior (closedGeodesicHull (liftedCarrierComponent B F d)) := ⟨x,hxd,rfl⟩
    rwa [←projected_hull_component_independent B hc F hConnected c d] at hp

end WP.V5.Local.HullComponents
