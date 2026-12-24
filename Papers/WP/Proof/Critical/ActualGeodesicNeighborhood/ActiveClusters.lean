import Papers.WP.Proof.Critical.ActualGeodesicNeighborhood.Core

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.GeodesicNeighborhood
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel
open WP.Critical.ShortConfiguration

/-- Every actual active simple-tuple cluster has its actual RN INSIDE the
SAME previously constructed original supporting piece, with its genuine
ambient-compatible interior map and EVERY-basepoint pi1 surjection. All
network/basepoint/axis representation choices are constructed internally. -/
theorem exists_activeCluster_neighborhood_core_map (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (l : SL2Lift (sourceDeck B.surface))
    {r : ℕ} (γ : Fin r → B.curves.Primitive) (hinj : Function.Injective γ)
    (hsimple : ∀ i, SimpleTrace B (γ i)) (L : ℝ) (hL : 0 < L)
    (hlength : ∀ i, B.curves.length (γ i) ≤ L) (a : ActiveCurveCluster B γ) :
    let Q := (CoreAmbientCut.activeClusterSupportingPieceData B hc l
      γ hinj hsimple L hL hlength a).piece
    let N := CarrierAxes.actualClusterNetwork B hc γ hinj hsimple L hL hlength a.val
    ∃ D : NeighborhoodData N, ∃ f : C(D.region, Q.model.surface.Point),
      D.region ⊆ Q.point '' intrinsicInterior Q.model ∧
      (∀ p, Q.point (f p) = p.val) ∧
      (∀ p, f p ∈ intrinsicInterior Q.model) ∧
      (∀ p, Function.Surjective (FundamentalGroup.map f p)) := by
  let N := CarrierAxes.actualClusterNetwork B hc γ hinj hsimple L hL hlength a.val
  let : PreconnectedSpace N.support := clusterNetwork_preconnectedSpace B γ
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
  exact exists_neighborhood_core_map B hc l (clusterPrimitives B γ a.val) z hz N hN hNon
    (fun e => ⟨(B.curves.representative ((clusterTuple B γ a.val) e.1)).axis,
      (B.curves.representative ((clusterTuple B γ a.val) e.1)).isometry, fun _ => rfl⟩)

end WP.V5.Stage1.GeodesicNeighborhood
