import Papers.WP.Proof.Geometry.ActualCoreAmbientCut.Support
import Papers.WP.Proof.Critical.ActualCarrierGroup

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.CoreAmbientCut
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.Critical.ShortConfiguration

/-- The COMPLETE original SupportingPieceData for every actual active
cluster of the original simple physical tuple. The actual network,
preconnectedness, basepoint, nonannularity, intrinsic completion, formal
slots, source hull and minimality are all constructed. No network,
SupportingPieceClassics, desired support or statistical field is assumed. -/
def activeClusterSupportingPieceData (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (l : SL2Lift (sourceDeck B.surface))
    {r : ℕ} (γ : Fin r → B.curves.Primitive) (hinj : Function.Injective γ)
    (hsimple : ∀ i, SimpleTrace B (γ i)) (L : ℝ) (hL : 0 < L)
    (hlength : ∀ i, B.curves.length (γ i) ≤ L) (a : ActiveCurveCluster B γ) :
    SupportingPieceData B (clusterPrimitives B γ a.val) := by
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
  exact actualSupportingPieceData B hc l (clusterPrimitives B γ a.val) z hz N hN hNon

/-- The original exact full record is inhabited for every actual active
simple-tuple cluster, with no independent representation premise. -/
theorem exists_activeClusterSupportingPieceData (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (l : SL2Lift (sourceDeck B.surface))
    {r : ℕ} (γ : Fin r → B.curves.Primitive) (hinj : Function.Injective γ)
    (hsimple : ∀ i, SimpleTrace B (γ i)) (L : ℝ) (hL : 0 < L)
    (hlength : ∀ i, B.curves.length (γ i) ≤ L) (a : ActiveCurveCluster B γ) :
    Nonempty (SupportingPieceData B (clusterPrimitives B γ a.val)) :=
  ⟨activeClusterSupportingPieceData B hc l γ hinj hsimple L hL hlength a⟩

end WP.V5.Stage1.CoreAmbientCut
