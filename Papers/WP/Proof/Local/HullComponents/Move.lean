import Papers.WP.Proof.Local.HullComponents.Original

noncomputable section
set_option autoImplicit false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.HullComponents
open WP.V5.Local.GraphOrbits WP.V5.Local.ClusterHulls
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

lemma deck_image_graph (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (F : Finset B.curves.Primitive) (g : B.surface.Γ) :
    g.val '' (B.surface.project ⁻¹' carrier B F)=B.surface.project ⁻¹' carrier B F := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    change B.surface.project (g.val w) ∈ carrier B F
    rwa [project_deck B hc g]
  · intro hz
    refine ⟨g.val.symm z,?_,g.val.apply_symm_apply z⟩
    change B.surface.project (g.val.symm z) ∈ carrier B F
    have he := project_deck B hc g⁻¹ z
    change B.surface.project (g.val.symm z)=B.surface.project z at he
    rwa [he]

/-- Every GIVEN actual source deck transformation sends a whole actual
lift component to a whole actual component. No connectedness of the total
finite graph and no new component action/interface is needed. -/
theorem deck_move_component (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (F : Finset B.curves.Primitive) (c : ConnectedComponents (B.surface.project ⁻¹' carrier B F))
    (g : B.surface.Γ) :
    ∃ d : ConnectedComponents (B.surface.project ⁻¹' carrier B F),
      g.val '' liftedCarrierComponent B F c=liftedCarrierComponent B F d := by
  obtain ⟨x,hxc⟩ := ConnectedComponents.surjective_coe c
  have hy : g.val x.val ∈ B.surface.project ⁻¹' carrier B F := by
    change B.surface.project (g.val x.val) ∈ carrier B F
    rw [project_deck B hc g]
    exact x.property
  let y : B.surface.project ⁻¹' carrier B F := ⟨g.val x.val,hy⟩
  refine ⟨ConnectedComponents.mk y,?_⟩
  rw [carrier_component_eq_componentIn B F c x hxc,
    carrier_component_eq_componentIn B F (ConnectedComponents.mk y) y rfl]
  have he := g.val.toHomeomorph.image_connectedComponentIn x.property
  change g.val '' connectedComponentIn (B.surface.project ⁻¹' carrier B F) x.val=
    connectedComponentIn (g.val '' (B.surface.project ⁻¹' carrier B F)) (g.val x.val) at he
  rw [deck_image_graph B hc F g] at he
  exact he

end WP.V5.Local.HullComponents
