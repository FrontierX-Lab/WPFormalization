import Papers.WP.Proof.Geometry.ActualSupportFilling.Interior
import Mathlib.Topology.Connected.Basic

/-! OWN proper nested support boundary witness. No classification, support
equality or new geometric constructor is assumed. -/
noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Stage1.CarrierReverse
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry

/-- A proper nonempty actual supporting interior inside a connected open
region has a complete physical boundary circle meeting that region. -/
theorem proper_nested_boundary_meeting (B:BorderedGeometry.{u,v})
    (Q:IntrinsicPiece B) (RQ:IntrinsicRegionData B Q) (Y:Set B.surface.Point)
    (hY:IsPreconnected Y)
    (hsub:Q.point '' intrinsicInterior Q.model⊆Y)
    (hn:(Q.point '' intrinsicInterior Q.model).Nonempty)
    (hne:Q.point '' intrinsicInterior Q.model≠Y) :
    ∃j:Fin Q.model.boundaries,
      (B.curves.trace (Q.primitiveProjection (Q.boundary.curve j))∩Y).Nonempty := by
  by_contra hnone
  obtain ⟨p,hp⟩:=hn
  have hYsub:Y⊆Q.point '' intrinsicInterior Q.model:=by
    apply hY.subset_of_closure_inter_subset Q.image_open ⟨p,hsub hp,hp⟩
    rintro x ⟨hxcl,hxY⟩
    by_contra hx
    have hfr:x∈frontier (Q.point '' intrinsicInterior Q.model):=by
      rw [frontier,Q.image_open.interior_eq]
      exact ⟨hxcl,hx⟩
    rw [RQ.frontier_image] at hfr
    obtain ⟨j,hj⟩:=mem_iUnion.mp hfr
    exact hnone ⟨j,x,hj,hxY⟩
  exact hne (Subset.antisymm hsub hYsub)

end WP.V5.Stage1.CarrierReverse
