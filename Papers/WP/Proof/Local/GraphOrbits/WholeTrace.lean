import Papers.WP.Proof.Local.ClusterHulls.LiftedLines
import Papers.WP.Proof.Local.BoundaryWords.TracePartition
import Papers.WP.Proof.Local.NativeWordHull.CompactImage

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.GraphOrbits
open WP.V5.Local.ClusterHulls WP.V5.Local.BoundaryWords
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (F : Finset B.curves.Primitive)
  (c : ConnectedComponents (B.surface.project ⁻¹' carrier B F))

include hc in
/-- One actual graph-component projection contains a WHOLE primitive trace
as soon as it meets that trace. Actual same-source fibers supply one common
lifted axis, which stays in the same true component. -/
lemma component_image_contains_trace (gamma : B.curves.Primitive) (hg : gamma ∈ F)
    (hMeet : (B.curves.trace gamma ∩ B.surface.project '' liftedCarrierComponent B F c).Nonempty) :
    B.curves.trace gamma ⊆ B.surface.project '' liftedCarrierComponent B F c := by
  obtain ⟨p,⟨_,⟨t,rfl⟩,ht⟩,q,hq,hqp⟩ := hMeet
  obtain ⟨g,hgq⟩ := (B.surface.fibers ((B.curves.representative gamma).axis t)
    ((B.curves.representative gamma).in_domain t) q (hc ▸ mem_univ q)).mp (ht.trans hqp.symm)
  have hLine := whole_axis_in_component B F hc gamma hg g c t (by rw [hgq]; exact hq)
  rintro p' ⟨_,⟨s,rfl⟩,hsp⟩
  refine ⟨g.val ((B.curves.representative gamma).axis s),hLine ⟨_,mem_range_self s,rfl⟩,?_⟩
  exact (project_deck B hc g _).trans hsp

lemma component_image_nonempty : (B.surface.project '' liftedCarrierComponent B F c).Nonempty := by
  obtain ⟨q,hq⟩ := ConnectedComponents.surjective_coe c
  exact ⟨B.surface.project q.val,q.val,⟨q.property,hq⟩,rfl⟩

end WP.V5.Local.GraphOrbits
