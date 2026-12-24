import Papers.WP.Proof.Geometry.JointCarrierArea.NullProjection
import Papers.WP.Proof.Local.BoundaryWords.TracePartition
import Papers.WP.Proof.External.ShortIntrinsicRegionGeometry

noncomputable section
set_option autoImplicit false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.JointCarrierArea
open Set MeasureTheory WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Local WP.V5.Local.Joint

/-- The whole literal finite geodesic graph has area zero, including the
empty graph and nonsimple individual traces. No intersection-count bound. -/
theorem carrier_area_zero (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive) :
    B.surface.area (carrier B s) = 0 := by
  change B.surface.area (⋃ gamma ∈ s, B.curves.trace gamma) = 0
  exact (measure_biUnion_null_iff s.countable_toSet).mpr fun gamma _ =>
    primitive_projected_area_zero B.surface hc l (B.curves.representative gamma)

/-- Cutting away this actual geodesic graph does not alter any ambient
region's area. No assumption about the topology of cut components is used. -/
theorem area_sdiff_carrier (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
    (U : Set B.surface.Point) :
    B.surface.area (U \ carrier B s) = B.surface.area U :=
  measure_sdiff_null (carrier_area_zero B hc l s)

/-- The exact SAME intrinsic area is retained after removing the actual
word graph from its ambient open image. The normal region companion supplies
only its already-existing genuine area identification, not any estimate. -/
theorem intrinsic_area_eq_graph_complement (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (l : SL2Lift (sourceDeck B.surface))
    (s : Finset B.curves.Primitive) (P : IntrinsicPiece B) (RG : IntrinsicRegionData B P) :
    P.model.surface.area univ =
      B.surface.area ((P.point '' intrinsicInterior P.model) \ carrier B s) := by
  rw [area_sdiff_carrier B hc l s,RG.area_image]

/-- The actual graph-cut interior is OPEN, so its components are the
appropriate open regions for the missing disk/cusp/collar divergence step. -/
theorem isOpen_intrinsic_graph_complement (B : BorderedGeometry.{u,v})
    (s : Finset B.curves.Primitive) (P : IntrinsicPiece B) :
    IsOpen ((P.point '' intrinsicInterior P.model) \ carrier B s) :=
  P.image_open.sdiff (WP.V5.Local.BoundaryWords.carrier_isCompact B s).isClosed

/-- All carried traces are removed from precisely the same actual support
interior; this is a set identity for the original support record. -/
theorem support_carrier_subset (B : BorderedGeometry.{u,v})
    (s : Finset B.curves.Primitive) (S : SupportingPieceData B s) :
    carrier B s ⊆ S.piece.point '' intrinsicInterior S.piece.model := by
  intro p hp
  obtain ⟨gamma,hgamma,hp⟩ := mem_iUnion₂.mp hp
  exact S.contains gamma hgamma hp

end WP.V5.Stage1.JointCarrierArea
