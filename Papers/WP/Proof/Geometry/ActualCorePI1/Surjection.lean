import Papers.WP.Proof.Geometry.ActualCorePI1.Monodromy
import Papers.WP.Proof.External.ShortSupportingConstructionGeometry
import Papers.WP.Proof.Geometry.ActualCoreAmbientCut.ActiveClusters

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.CorePI1
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortSupportingConstructionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.Critical.ShortConfiguration

section Actual
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon

/-- Surjectivity into the ACTUAL intrinsic completion follows from the
proved original monodromy image, and its actual full-orbit π₁ bijection. -/
theorem actualCarrierPoint_pi1_surjective_base :
    Function.Surjective (FundamentalGroup.map (actualCarrierPoint B hc l s z hz N hN hNon)
      ⟨B.surface.project z, hN.symm ▸ hz⟩) := by
  have hs := (pi1_mapOfEq_surjective_iff (carrierFullMap B hc l s z hz N hN hNon)
    (carrierFullMap_base B hc l s z hz N hN hNon)).mp
    (carrierFullMap_pi1_surjective B hc l s z hz N hN hNon)
  exact pi1_map_surjective_of_comp (actualCarrierPoint B hc l s z hz N hN hNon)
    (actualFullOrbitMap B hc l s z hz N hN hNon) _
    (actualFullOrbitMap_pi1_bijective B hc l s z hz N hN hNon _).1 hs

/-- Literal ALL-basepoints π₁-surjectivity. Actual graph path connectedness
is derived from its existing genuine CW realization and preconnectedness. -/
theorem actualCarrierPoint_pi1_surjective (p : N.support) :
    Function.Surjective (FundamentalGroup.map (actualCarrierPoint B hc l s z hz N hN hNon) p) := by
  let : _root_.Topology.CWComplex (univ : Set N.support) := networkCW N
  let : PathConnectedSpace N.support := {
    nonempty := ⟨⟨B.surface.project z, hN.symm ▸ hz⟩⟩
    joined := fun x y => WP.Topology.FiniteGraphPI1.joined_of_cw_preconnected x y }
  exact pi1_map_surjective_all_basepoints (actualCarrierPoint B hc l s z hz N hN hNon)
    ⟨B.surface.project z, hN.symm ▸ hz⟩
    (actualCarrierPoint_pi1_surjective_base B hc l s z hz N hN hNon) p

/-- COMPLETE existing carrier-realization record for the SAME constructed
original intrinsic piece. Its continuous map, ambient triangle, true
interior and all-basepoints π₁-surjection are all PROVED, never premises. -/
def actualSupportingCarrierRealization : SupportingCarrierRealization (Q) N where
  point := actualCarrierPoint B hc l s z hz N hN hNon
  ambient := actualCarrierPoint_ambient B hc l s z hz N hN hNon
  interior := actualCarrierPoint_interior B hc l s z hz N hN hNon
  surjective := actualCarrierPoint_pi1_surjective B hc l s z hz N hN hNon
end Actual

/-- The complete ACTUAL carrier realization for the SAME supporting piece
already constructed for each actual active simple physical tuple cluster.
No network, supporting piece, π₁-surjection or statistical field is assumed. -/
def activeClusterSupportingCarrierRealization (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (l : SL2Lift (sourceDeck B.surface))
    {r : ℕ} (γ : Fin r → B.curves.Primitive) (hinj : Function.Injective γ)
    (hsimple : ∀ i, SimpleTrace B (γ i)) (L : ℝ) (hL : 0 < L)
    (hlength : ∀ i, B.curves.length (γ i) ≤ L) (a : ActiveCurveCluster B γ) :
    SupportingCarrierRealization
      (CoreAmbientCut.activeClusterSupportingPieceData B hc l γ hinj hsimple L hL hlength a).piece
      (CarrierAxes.actualClusterNetwork B hc γ hinj hsimple L hL hlength a.val) := by
  let N := CarrierAxes.actualClusterNetwork B hc γ hinj hsimple L hL hlength a.val
  letI : PreconnectedSpace N.support := clusterNetwork_preconnectedSpace B γ
    (ActualEndpoint.source_segment_geometry B hc) hinj hsimple L hL hlength a.val
  have hN : N.support = carrier B (clusterPrimitives B γ a.val) :=
    (clusterNetwork_support B γ (ActualEndpoint.source_segment_geometry B hc)
      hinj hsimple L hL hlength a.val).trans (clusterPrimitives_carrier B γ a.val).symm
  have hNE := clusterNetwork_support_nonempty B γ
    (ActualEndpoint.source_segment_geometry B hc) hinj hsimple L hL hlength a.val
  let p := hNE.choose
  have hp : p ∈ N.support := hNE.choose_spec
  let z := (B.surface.surjective_on_domain p).choose
  have hzp : B.surface.project z = p := (B.surface.surjective_on_domain p).choose_spec.2
  have hz : B.surface.project z ∈ carrier B (clusterPrimitives B γ a.val) := by
    rw [← hN, hzp]
    exact hp
  have hNon : 2 ≤ (clusterPrimitives B γ a.val).card ∨
      ∃ c ∈ clusterPrimitives B γ a.val, ¬SimpleTrace B c := by
    left
    rw [clusterPrimitives_card B γ hinj]
    exact a.property
  exact actualSupportingCarrierRealization B hc l (clusterPrimitives B γ a.val) z hz N hN hNon


end WP.V5.Stage1.CorePI1
