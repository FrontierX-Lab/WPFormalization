import Papers.WP.Proof.Geometry.ActualNormalizedCarrierReverse.Frontier
import Papers.WP.Proof.Local.CutSimplicity.BoundaryPairs
import Papers.WP.Proof.Critical.ShortConfigurationRecordingLoopLength

/-! Whole-boundary containment for ANY two real nested intrinsic pieces.
No reference word family, fullCut selector or numeric component tag occurs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.CutFillingMinimum
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.V5.Local.CutSimplicity
open WP.Critical.ShortConfiguration

theorem nested_boundary_trace_subset (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
    (P Q:IntrinsicPiece B) (RP:IntrinsicRegionData B P) (RQ:IntrinsicRegionData B Q)
    (hSub:Q.point '' intrinsicInterior Q.model⊆P.point '' intrinsicInterior P.model)
    (j:Fin Q.model.boundaries)
    (hMeet:(B.curves.trace (Q.primitiveProjection (Q.boundary.curve j))∩
      (P.point '' intrinsicInterior P.model)).Nonempty) :
    B.curves.trace (Q.primitiveProjection (Q.boundary.curve j))⊆
      P.point '' intrinsicInterior P.model :=by
  obtain ⟨p,hp,hpP⟩:=hMeet
  have hAll (k:Fin P.model.boundaries):
      Disjoint (B.curves.trace (Q.primitiveProjection (Q.boundary.curve j)))
        (B.curves.trace (P.primitiveProjection (P.boundary.curve k))):=by
    let gamma:=P.primitiveProjection (P.boundary.curve k)
    have hAvoid:Disjoint (B.curves.trace gamma) (P.point '' intrinsicInterior P.model):=
      (disjoint_frontier_iff_isOpen.mpr P.image_open).mono_left
        (boundary_trace_subset_frontier B P RP k)
    have hNe:gamma≠Q.primitiveProjection (Q.boundary.curve j):=by
      intro he
      exact Set.disjoint_left.mp hAvoid (he ▸ hp) hpP
    exact (boundary_disjoint_foreign B hc Q RQ gamma (hAvoid.mono_right hSub) j hNe).symm
  apply (primitive_trace_preconnected B (Q.primitiveProjection (Q.boundary.curve j))).subset_of_closure_inter_subset
    P.image_open ⟨p,hp,hpP⟩
  rintro x ⟨hxClosure,hxTrace⟩
  by_contra hxP
  have hFront:x∈frontier (P.point '' intrinsicInterior P.model):=by
    rw [frontier,P.image_open.interior_eq]
    exact ⟨hxClosure,hxP⟩
  rw [RP.frontier_image] at hFront
  obtain ⟨k,hk⟩:=mem_iUnion.mp hFront
  exact Set.disjoint_left.mp (hAll k) hxTrace hk

end WP.V5.CutFillingMinimum
