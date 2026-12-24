import Papers.WP.Proof.Critical.ActualSupportEuler.SourcePiece
import Papers.WP.Proof.Geometry.ActualCorePI1.Surjection
import Papers.WP.Proof.Critical.ShortConfigurationRecordingSupportBudget

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.SupportEuler
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel
open WP.Critical.ShortConfiguration

/-- The own topology budget for the SAME actual constructed original core:
genuine finite graph generators, genuine carrier π₁ surjection and genuine
singular Euler/Hurewicz comparison supply every former interface argument. -/
theorem actualCorePiece_negativeEuler_le (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (l : SL2Lift (sourceDeck B.surface))
    (s : Finset B.curves.Primitive) (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
    (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
    (hN : N.support = carrier B s)
    (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ) :
    (CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon).model.negativeEuler ≤ Nat.card N.Edge :=
  supporting_piece_negativeEuler_le _ N
    (actualCorePiece_surfaceClassics B hc l s z hz N hN hNon)
    (CorePI1.actualSupportingCarrierRealization B hc l s z hz N hN hNon)
    ⟨B.surface.project z, hN.symm ▸ hz⟩

end WP.V5.Stage1.SupportEuler
