import Papers.WP.Proof.Local.GraphOrbits.Coverage
import Papers.WP.Proof.Local.ClusterHulls.HullTransport
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.GraphOrbits
open WP.V5.Local.ClusterHulls WP.V5.Local.BoundaryWords WP.V5.Local.NativeWordHull
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry

lemma carrier_component_eq_componentIn (B : BorderedGeometry.{u,v})
    (F : Finset B.curves.Primitive) (c : ConnectedComponents (B.surface.project ⁻¹' carrier B F))
    (x : B.surface.project ⁻¹' carrier B F) (hxc : ConnectedComponents.mk x=c) :
    liftedCarrierComponent B F c=connectedComponentIn (B.surface.project ⁻¹' carrier B F) x.val := by
  rw [connectedComponentIn_eq_image x.property]
  ext z
  constructor
  · rintro ⟨hz,hzC⟩
    exact ⟨⟨z,hz⟩,ConnectedComponents.coe_eq_coe'.mp (hzC.trans hxc.symm),rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨q.property,(ConnectedComponents.coe_eq_coe'.mpr hq).trans hxc⟩

/-- Transitivity is DERIVED for literal components of the same connected
finite geodesic graph. The common deck element comes from actual source
fibers after proved whole-component surjectivity. -/
theorem components_deck_transitive (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (F : Finset B.curves.Primitive) (hConnected : IsPreconnected (carrier B F))
    (c d : ConnectedComponents (B.surface.project ⁻¹' carrier B F)) :
    ∃ g : B.surface.Γ, g.val '' liftedCarrierComponent B F c=liftedCarrierComponent B F d := by
  obtain ⟨y,hyd⟩ := ConnectedComponents.surjective_coe d
  have hyD : y.val ∈ liftedCarrierComponent B F d := ⟨y.property,hyd⟩
  have hyC : B.surface.project y.val ∈ B.surface.project '' liftedCarrierComponent B F c := by
    rw [component_project_image B hc F hConnected c]
    exact y.property
  obtain ⟨x,hxC,hxy⟩ := hyC
  obtain ⟨g,hg⟩ := (B.surface.fibers x (hc ▸ mem_univ x) y.val (hc ▸ mem_univ _)).mp hxy
  let G := B.surface.project ⁻¹' carrier B F
  have hG : g.val '' G=G := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      change B.surface.project (g.val w) ∈ carrier B F
      rwa [project_deck B hc g]
    · intro hzG
      refine ⟨g.val.symm z,?_,g.val.apply_symm_apply z⟩
      change B.surface.project (g.val.symm z) ∈ carrier B F
      have he := project_deck B hc g⁻¹ z
      change B.surface.project (g.val.symm z)=B.surface.project z at he
      rwa [he]
  refine ⟨g,?_⟩
  rw [carrier_component_eq_componentIn B F c ⟨x,hxC.1⟩ hxC.2,
    carrier_component_eq_componentIn B F d y hyd]
  change g.val '' connectedComponentIn G x=connectedComponentIn G y.val
  have he := g.val.toHomeomorph.image_connectedComponentIn hxC.1
  change g.val '' connectedComponentIn G x=connectedComponentIn (g.val '' G) (g.val x) at he
  exact he.trans (by rw [hG,hg])

/-- Projected real hull interiors do not depend on the chosen actual lift
component of a connected finite primitive graph. -/
theorem projected_hull_component_independent (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (F : Finset B.curves.Primitive) (hConnected : IsPreconnected (carrier B F))
    (c d : ConnectedComponents (B.surface.project ⁻¹' carrier B F)) :
    B.surface.project '' interior (closedGeodesicHull (liftedCarrierComponent B F c))=
      B.surface.project '' interior (closedGeodesicHull (liftedCarrierComponent B F d)) := by
  obtain ⟨g,hg⟩ := components_deck_transitive B hc F hConnected c d
  rw [←hg,hull_interior_image,Set.image_image]
  apply Set.image_congr
  intro z _hz
  exact (project_deck B hc g z).symm

/-- The support selected by the SAME normal supporting-piece data equals
an arbitrary real lift component's projected hull. No new geometric or
statistical identity is an assumption. -/
theorem component_hull_eq_support (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (F : Finset B.curves.Primitive) (hConnected : IsPreconnected (carrier B F))
    (P : SupportingPieceData B F) (c : ConnectedComponents (B.surface.project ⁻¹' carrier B F)) :
    B.surface.project '' interior (closedGeodesicHull (liftedCarrierComponent B F c))=
      P.piece.point '' intrinsicInterior P.piece.model := by
  rw [P.image_eq_hull]
  exact projected_hull_component_independent B hc F hConnected c P.liftComponent

end WP.V5.Local.GraphOrbits
