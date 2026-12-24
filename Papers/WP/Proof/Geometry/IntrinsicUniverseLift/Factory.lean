import Papers.WP.Proof.Geometry.IntrinsicUniverseLift.Region
import Papers.WP.Proof.Topology.ActualFiniteCutCanonicalRegion

noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.IntrinsicULift
open Set
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable (B : BorderedGeometry.{u, v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))

local instance : DiscreteTopology l.group :=
  WP.V5.Stage1.CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ :=
  WP.V5.Stage1.CoherentLift.source_lift_free B.surface l

variable (F : Finset B.curves.Primitive)
  (hs : ∀ γ ∈ F, Set.InjOn (B.surface.project ∘ (B.curves.representative γ).axis)
    (Ico 0 (B.curves.length γ)))
  (hd : ∀ γ ∈ F, ∀ δ ∈ F, γ ≠ δ → Disjoint (B.curves.trace γ) (B.curves.trace δ))
  (z : ℍ) (hz : z ∈ FiniteCut.cutOpen l.group
    (WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut B.surface hc B.curves l F))

local notation "FSL" => WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut B.surface hc B.curves l F
local notation "HS" => WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hc B.curves l F hs
local notation "HD" => WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hc B.curves l F hd
local notation "HF" => WP.V5.Stage1.CoherentLift.source_lift_finite_area B.surface hc l
local notation "SLP" => FiniteCut.IntrinsicBoundary.intrinsicPiece l.group FSL z hz HF HS HD

/-- An original-source intrinsic piece is actually produced from the old
genuine SL finite-cut factory for the literal mapped original cut. Its only
cut hypotheses are the original simplicity, disjointness and actual lift
point lying in that cut complement; no desired piece/companion is a field. -/
def sourceFiniteCutPiece : IntrinsicPiece B := sourcePiece B hc l SLP

theorem sourceFiniteCutPiece_region :
    IntrinsicRegionData B (sourceFiniteCutPiece B hc l F hs hd z hz) :=
  sourcePiece_region B hc l SLP
    (FiniteCut.RegionCompletion.intrinsicRegionData l.group FSL z hz HS HD HF)

theorem sourceFiniteCutPiece_boundaryData :
    IntrinsicBoundaryData B (sourceFiniteCutPiece B hc l F hs hd z hz) :=
  sourcePiece_boundaryData B hc l SLP
    (FiniteCut.IntrinsicBoundary.intrinsicBoundaryData l.group FSL z hz HF HS HD)

/-- Both physical semantic companions accompany the SAME actual source
finite-cut piece, not separately chosen partial records. -/
theorem sourceFiniteCutPiece_companions :
    IntrinsicRegionData B (sourceFiniteCutPiece B hc l F hs hd z hz) ∧
      IntrinsicBoundaryData B (sourceFiniteCutPiece B hc l F hs hd z hz) :=
  ⟨sourceFiniteCutPiece_region B hc l F hs hd z hz,
    sourceFiniteCutPiece_boundaryData B hc l F hs hd z hz⟩

theorem sourceFiniteCutPiece_point :
    (sourceFiniteCutPiece B hc l F hs hd z hz).point =
      (fun p => WP.V5.Stage1.CoherentLift.sourceIsometry B.surface hc l
        (FiniteCut.closedPieceAmbientMap l.group FSL z p.down)) := rfl

end WP.V5.Stage1.IntrinsicULift
