import Papers.WP.Proof.Critical.ActualSurvivingBoundary.Source
import Papers.WP.Proof.Critical.ShortConfigurationRecordingSupportBudget
import Papers.WP.Proof.Geometry.SourceLoopStraightening.Whole

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.SurvivingBoundary
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortSupportingConstructionGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ δ ∈ s, ¬SimpleTrace B δ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "CY" => WP.Topology.FiniteCyclicInterval.classics
variable (D : NeighborhoodData N)

/-- Whole physical supporting perimeter, including duplicate ambient-side
images. The exact surviving-cycle injection is genuinely constructed. -/
theorem actual_boundaryLength_le
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    boundaryLength (Q).boundary ≤ 2 * ∑ e, (N.finish e - N.start e) :=
  supporting_piece_boundaryLength_le hc (SourceLoops.sourceLoopStraightening B hc l)
    (Q) N D CY (actualSupportingBoundaryRealization B hc l s z hz N hN hNon D hD)

/-- Whole FORMAL boundary count, with the original edge cap and without
ambient parallel-class deduplication. -/
theorem actual_boundaries_le
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    (Q).model.boundaries ≤ 2 * Nat.card N.Edge :=
  supporting_piece_boundaries_le (Q) N D CY
    (actualSupportingBoundaryRealization B hc l s z hz N hN hNon D hD)

end WP.V5.Stage1.SurvivingBoundary
