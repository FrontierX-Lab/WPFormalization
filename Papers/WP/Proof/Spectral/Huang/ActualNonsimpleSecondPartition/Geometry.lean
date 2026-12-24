import Papers.WP.Proof.Spectral.Huang.PrimitiveCarrierSource.Geometry
import Papers.WP.Proof.Geometry.ActualPrimitiveNetwork.Support
import Papers.WP.Proof.Local.ClusterHulls.ProjectedHulls

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.NSSecond
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.External.ShortIntrinsicBoundaryGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Stage1.CarrierSourceExistence WP.V5.Stage1.PrimitiveNetwork

/-- The literal geometric minimum is unique amongst actual completed
supporting regions, without selected factories in the public statement. -/
theorem minimal_carrier_image_unique (B:BorderedGeometry.{u,v})
 (gamma:B.curves.Primitive) (P Q:IntrinsicPiece B)
 (RP:IntrinsicRegionData B P)(BP:IntrinsicBoundaryData B P)
 (RQ:IntrinsicRegionData B Q)(BQ:IntrinsicBoundaryData B Q)
 (hP:MinimalCarrierImage B gamma (P.point '' intrinsicInterior P.model))
 (hQ:MinimalCarrierImage B gamma (Q.point '' intrinsicInterior Q.model)):
 P.point '' intrinsicInterior P.model=Q.point '' intrinsicInterior Q.model:=
 Subset.antisymm (hP.2 Q RQ BQ hQ.1) (hQ.2 P RP BP hP.1)

/-- Actual primitive NS trace-disjointness is EQUIVALENT to disjoint
interiors of its TWO genuine minimal normalized carriers. No carrier
isometry or desired disjointness is assumed. -/
theorem minimal_carriers_disjoint_iff (B:BorderedGeometry.{u,v})
 (hc:B.surface.domain=univ)(l:SL2Lift (sourceDeck B.surface))
 (gamma delta:B.curves.Primitive)(hg:¬SimpleTrace B gamma)(hd:¬SimpleTrace B delta)
 (P Q:IntrinsicPiece B)
 (RP:IntrinsicRegionData B P)(BP:IntrinsicBoundaryData B P)
 (RQ:IntrinsicRegionData B Q)(BQ:IntrinsicBoundaryData B Q)
 (hP:MinimalCarrierImage B gamma (P.point '' intrinsicInterior P.model))
 (hQ:MinimalCarrierImage B delta (Q.point '' intrinsicInterior Q.model)):
 Disjoint (P.point '' intrinsicInterior P.model) (Q.point '' intrinsicInterior Q.model) ↔
 Disjoint (B.curves.trace gamma) (B.curves.trace delta):=by
 constructor
 · intro hD
   exact hD.mono hP.1 hQ.1
 · intro hD
   let S:=actualNonsimpleSupport B hc l gamma hg
   let U:=actualNonsimpleSupport B hc l delta hd
   have hSM:MinimalCarrierImage B gamma (S.piece.point '' intrinsicInterior S.piece.model):=by
    refine ⟨S.contains gamma (Finset.mem_singleton_self gamma),?_⟩
    intro A RA BA ha
    apply S.minimal A RA BA
    intro eta he
    have heq:eta=gamma:=Finset.mem_singleton.mp he
    subst eta
    exact ha
   have hUM:MinimalCarrierImage B delta (U.piece.point '' intrinsicInterior U.piece.model):=by
    refine ⟨U.contains delta (Finset.mem_singleton_self delta),?_⟩
    intro A RA BA ha
    apply U.minimal A RA BA
    intro eta he
    have heq:eta=delta:=Finset.mem_singleton.mp he
    subst eta
    exact ha
   have hPS:=minimal_carrier_image_unique B gamma P S.piece RP BP S.region S.boundary hP hSM
   have hQU:=minimal_carrier_image_unique B delta Q U.piece RQ BQ U.region U.boundary hQ hUM
   rw [hPS,hQU]
   apply WP.V5.Local.ClusterHulls.supporting_interiors_disjoint B hc {gamma} {delta} S U
   simpa [carrier] using hD

end WP.V5.NSSecond
