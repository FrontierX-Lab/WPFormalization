import Papers.WP.Proof.Topology.IntrinsicCompletion.BoundarySlots
import Papers.WP.Proof.External.ShortIntrinsicCompletionGeometry
import Papers.WP.Proof.Geometry.ActualCorePI1.HomotopyMaps

/-! OWN complete formal-slot transport from a genuine same-image completion.
An isometry is NOT inferred from image equality: the actual factory produces
that normal completion separately. No slot-bijection/source field is added. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
namespace WP.V5.Stage1.IntrinsicCompletion
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicCompletionGeometry
variable {B : BorderedGeometry.{u,v}} {P Q : IntrinsicPiece B} (e : SameImageCompletionData P Q)

def boundaryHomeomorph : intrinsicBoundary P.model ≃ₜ intrinsicBoundary Q.model :=
  e.point.toHomeomorph.subtype e.boundary

/-- Formal circles, not their possibly repeated ambient-geodesic shadows. -/
def slotEquiv : Fin P.model.boundaries ≃ Fin Q.model.boundaries :=
  (componentIndex P.model P.boundary).symm.trans
    ((WP.V5.Local.CoreSL.componentEquiv (boundaryHomeomorph e)).trans
      (componentIndex Q.model Q.boundary))

lemma slotEquiv_trace_subset (i : Fin P.model.boundaries) :
    e.point '' P.model.curves.trace (P.boundary.curve i) ⊆
      Q.model.curves.trace (Q.boundary.curve (slotEquiv e i)) := by
  rintro _ ⟨x,hx,rfl⟩
  let p : intrinsicBoundary P.model :=
    ⟨x,P.boundary.cover ▸ Set.mem_iUnion.mpr ⟨i,hx⟩⟩
  have hi := componentIndex_mk P.model P.boundary p i hx
  apply (componentIndex_mk_iff Q.model Q.boundary (boundaryHomeomorph e p) (slotEquiv e i)).mp
  calc
    _ = componentIndex Q.model Q.boundary
        (WP.V5.Local.CoreSL.componentEquiv (boundaryHomeomorph e) (ConnectedComponents.mk p)) := rfl
    _ = componentIndex Q.model Q.boundary
        (WP.V5.Local.CoreSL.componentEquiv (boundaryHomeomorph e)
          ((componentIndex P.model P.boundary).symm i)) := by rw [←hi,Equiv.symm_apply_apply]
    _ = _ := rfl

/-- Entire intrinsic boundary traces correspond; this retains the full circle
and excludes both lost slots and accidental duplication of a formal circle. -/
theorem slotEquiv_trace (i : Fin P.model.boundaries) :
    e.point '' P.model.curves.trace (P.boundary.curve i) =
      Q.model.curves.trace (Q.boundary.curve (slotEquiv e i)) := by
  apply (slotEquiv_trace_subset e i).antisymm
  intro y hy
  let x := e.point.symm y
  have hxB : x ∈ intrinsicBoundary P.model := by
    apply (e.boundary x).mpr
    simpa only [x,IsometryEquiv.apply_symm_apply] using
      Q.boundary.cover ▸ Set.mem_iUnion.mpr ⟨slotEquiv e i,hy⟩
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (P.boundary.cover.symm ▸ hxB)
  have hyj : y ∈ Q.model.curves.trace (Q.boundary.curve (slotEquiv e j)) := by
    have h := slotEquiv_trace_subset e j ⟨x,hj,rfl⟩
    simpa only [x,IsometryEquiv.apply_symm_apply] using h
  have hji : slotEquiv e j=slotEquiv e i := by
    by_contra hne
    exact Set.disjoint_left.mp (Q.boundary.disjoint _ _ hne) hyj hy
  exact ⟨x,(slotEquiv e).injective hji ▸ hj,e.point.apply_symm_apply y⟩

/-- The SAME ambient point triangle transports each full boundary image. -/
theorem slotEquiv_ambient_trace (i : Fin P.model.boundaries) :
    B.curves.trace (P.primitiveProjection (P.boundary.curve i)) =
      B.curves.trace (Q.primitiveProjection (Q.boundary.curve (slotEquiv e i))) := by
  rw [WP.Critical.PantsCluster.intrinsicPiece_trace_projection,
    WP.Critical.PantsCluster.intrinsicPiece_trace_projection,←slotEquiv_trace e i,Set.image_image]
  congr 1
  funext p
  exact (e.ambient p).symm

/-- The literal completion map induces a bijection on actual based loops,
at every basepoint. This is not trace-network-to-ambient surjectivity. -/
theorem completion_pi1_bijective (x : P.model.surface.Point) :
    Function.Bijective (FundamentalGroup.map
      (⟨e.point,e.point.continuous⟩ : C(P.model.surface.Point,Q.model.surface.Point)) x) :=
  WP.V5.Stage1.CorePI1.pi1_map_homeomorph_bijective e.point.toHomeomorph x

end WP.V5.Stage1.IntrinsicCompletion
