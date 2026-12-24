import Papers.WP.Proof.Topology.IntrinsicCompletion.SlotTransport
import Papers.WP.Proof.Geometry.ActualSupportFilling.Interior
import Papers.WP.Proof.Critical.PantsClusterDomain

/-! OWN same-curve trace transport through the actual WHOLE intrinsic
completion. Its ambient triangle and the true interior injectivity are used;
no primitive bijection, filling preservation, or group identity is a field. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
namespace WP.V5.Stage1.PantsSupport
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicCompletionGeometry WP.Critical.PantsCluster

/-- Boundary-aware WHOLE completion identifies the intrinsic interiors. -/
theorem completion_interior_iff {B : BorderedGeometry.{u,v}} {P Q : IntrinsicPiece B}
    (e : SameImageCompletionData P Q) (p : P.model.surface.Point) :
    p ∈ intrinsicInterior P.model ↔ e.point p ∈ intrinsicInterior Q.model := by
  rw [intrinsic_interior_eq_compl_boundary P.model, intrinsic_interior_eq_compl_boundary Q.model]
  exact not_congr (e.boundary p)

/-- Two actual interior primitives projecting to the SAME original class
have their ENTIRE traces carried by the literal completion isometry. -/
theorem completion_trace {B : BorderedGeometry.{u,v}} {P Q : IntrinsicPiece B}
    (e : SameImageCompletionData P Q)
    (a : P.model.curves.Primitive) (b : Q.model.curves.Primitive)
    (ha : P.model.curves.trace a ⊆ intrinsicInterior P.model)
    (hb : Q.model.curves.trace b ⊆ intrinsicInterior Q.model)
    (he : P.primitiveProjection a = Q.primitiveProjection b) :
    e.point '' P.model.curves.trace a = Q.model.curves.trace b := by
  have him : P.point '' P.model.curves.trace a = Q.point '' Q.model.curves.trace b := by
    rw [← intrinsicPiece_trace_projection, ← intrinsicPiece_trace_projection, he]
  apply Set.Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    have hq : P.point p ∈ Q.point '' Q.model.curves.trace b := by
      rw [←him]
      exact ⟨p,hp,rfl⟩
    obtain ⟨q,hq,hqp⟩ := hq
    have heq : q = e.point p := Q.interior_injective (hb hq)
      ((completion_interior_iff e p).mp (ha hp)) (hqp.trans (e.ambient p).symm)
    exact heq ▸ hq
  · intro q hq
    have hp : Q.point q ∈ P.point '' P.model.curves.trace a := by
      rw [him]
      exact ⟨q,hq,rfl⟩
    obtain ⟨p,hp,hpq⟩ := hp
    refine ⟨p,hp,?_⟩
    exact Q.interior_injective ((completion_interior_iff e p).mp (ha hp)) (hb hq)
      ((e.ambient p).trans hpq)

end WP.V5.Stage1.PantsSupport
