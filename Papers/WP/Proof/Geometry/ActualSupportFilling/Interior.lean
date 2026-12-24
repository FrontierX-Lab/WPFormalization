import Papers.WP.Proof.Critical.PantsClusterEmbedding
import Papers.WP.Proof.External.ShortIntrinsicRegionGeometry

/-! Genuine normal intrinsic-interior recognition. Physical boundary slots
may share ambient images; only their true frontier semantics are used. -/
noncomputable section
universe u v
namespace WP.V5.Stage1.SupportFilling
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry

/-- Every original intrinsic point is interior or on the actual projected
frontier of its closed convex lift domain. -/
theorem intrinsic_point_interior_or_boundary (B : BorderedGeometry.{u,v})
    (p : B.surface.Point) : p ∈ intrinsicInterior B ∨ p ∈ intrinsicBoundary B := by
  obtain ⟨z, hz, rfl⟩ := B.surface.surjective_on_domain p
  by_cases hi : z ∈ interior B.surface.domain
  · exact Or.inl ⟨z, hi, rfl⟩
  · exact Or.inr ⟨z, by rw [B.surface.domain_closed.frontier_eq]; exact ⟨hz, hi⟩, rfl⟩

/-- The ENTIRE actual intrinsic boundary maps into the physical frontier of
this same actual open piece; no injectivity of ambient boundary images occurs. -/
theorem boundary_point_maps_frontier {B : BorderedGeometry.{u,v}} (Q : IntrinsicPiece B)
    (R : IntrinsicRegionData B Q) {p : Q.model.surface.Point}
    (hp : p ∈ intrinsicBoundary Q.model) :
    Q.point p ∈ frontier (Q.point '' intrinsicInterior Q.model) := by
  rw [← Q.boundary.cover] at hp
  obtain ⟨j, hj⟩ := mem_iUnion.mp hp
  rw [R.frontier_image]
  apply mem_iUnion.mpr
  refine ⟨j, ?_⟩
  rw [WP.Critical.PantsCluster.intrinsicPiece_trace_projection]
  exact ⟨p, hj, rfl⟩

/-- Boundary points cannot map into the open interior image. Together with
surjectivity of the original model this gives its WHOLE actual preimage. -/
theorem preimage_open_piece_eq_intrinsicInterior {B : BorderedGeometry.{u,v}}
    (Q : IntrinsicPiece B) (R : IntrinsicRegionData B Q) :
    Q.point ⁻¹' (Q.point '' intrinsicInterior Q.model) = intrinsicInterior Q.model := by
  ext p
  constructor
  · intro hp
    rcases intrinsic_point_interior_or_boundary Q.model p with hi | hb
    · exact hi
    · exact False.elim (Set.disjoint_left.mp
        (disjoint_frontier_iff_isOpen.mpr Q.image_open)
        (boundary_point_maps_frontier Q R hb) hp)
  · intro hp
    exact ⟨p, hp, rfl⟩

/-- Any actual primitive projecting to a trace wholly contained in this
open piece has its ENTIRE intrinsic trace in the true intrinsic interior. -/
theorem trace_interior_of_projected_containment {B : BorderedGeometry.{u,v}}
    (Q : IntrinsicPiece B) (R : IntrinsicRegionData B Q) (β : Q.model.curves.Primitive)
    (hγ : B.curves.trace (Q.primitiveProjection β) ⊆ Q.point '' intrinsicInterior Q.model) :
    Q.model.curves.trace β ⊆ intrinsicInterior Q.model := by
  intro p hp
  rw [← preimage_open_piece_eq_intrinsicInterior Q R]
  apply hγ
  rw [WP.Critical.PantsCluster.intrinsicPiece_trace_projection]
  exact ⟨p, hp, rfl⟩

/-- The existing actual lift-in-interior field yields precisely the first
two native-curve clauses required by FullSingleCurveFillingClassics. This is
not a filling assertion and introduces no primitive-boundary/classics field. -/
theorem exists_native_primitive_interior {B : BorderedGeometry.{u,v}}
    (Q : IntrinsicPiece B) (R : IntrinsicRegionData B Q) (γ : B.curves.Primitive)
    (hγ : B.curves.trace γ ⊆ Q.point '' intrinsicInterior Q.model) :
    ∃ β : Q.model.curves.Primitive, Q.primitiveProjection β = γ ∧
      Q.model.curves.trace β ⊆ intrinsicInterior Q.model := by
  obtain ⟨β, hβ⟩ := Q.lift_interior γ hγ
  exact ⟨β, hβ, trace_interior_of_projected_containment Q R β (hβ.symm ▸ hγ)⟩

end WP.V5.Stage1.SupportFilling
