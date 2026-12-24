import Papers.WP.Proof.Geometry.CarrierPrimitiveAxes.Noncyclic
import Papers.WP.Proof.Geometry.OriginalEndpointNetwork.Network
import Papers.WP.Proof.Critical.ShortConfigurationRecordingClusterNetworks

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierAxes
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint

/-- The literal graph of a whole original curve cluster, using the PROVED
source endpoint comparison rather than a global SegmentClassics premise. -/
def actualClusterNetwork (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    {r : ℕ} (γ : Fin r → B.curves.Primitive) (hinj : Function.Injective γ)
    (hsimple : ∀ i, SimpleTrace B (γ i)) (L : ℝ) (hL : 0 < L)
    (hlength : ∀ i, B.curves.length (γ i) ≤ L) (c : CurveCluster B γ) :
    EmbeddedNetwork.{u,0} B.surface.Point :=
  clusterNetwork B γ (ActualEndpoint.source_segment_geometry B hc) hinj hsimple L hL hlength c

/-- Every ACTUAL active cluster supplies a genuinely noncyclic actual carrier
subgroup and true generators with the source's unchanged graph-edge cap.
No RN/SP, desired genus/count field, asymptotic cusp cap or statistics. -/
theorem actual_active_cluster_group (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface)) {r : ℕ}
    (γ : Fin r → B.curves.Primitive) (hinj : Function.Injective γ)
    (hsimple : ∀ i, SimpleTrace B (γ i)) (L : ℝ) (hL : 0 < L)
    (hlength : ∀ i, B.curves.length (γ i) ≤ L) (a : ActiveCurveCluster B γ)
    (z : ℍ) (hz : B.surface.project z ∈
      (actualClusterNetwork B hc γ hinj hsimple L hL hlength a.val).support) :
    let H := CarrierMonodromy.carrierDeckGroup B.surface hc l
      (actualClusterNetwork B hc γ hinj hsimple L hL hlength a.val).support z hz
    ¬IsCyclic H ∧ ∃ s : Finset l.group,
      Subgroup.closure (s : Set l.group) = H ∧ s.card ≤ recordingEdgeCap r L := by
  let N := actualClusterNetwork B hc γ hinj hsimple L hL hlength a.val
  let : PreconnectedSpace N.support := clusterNetwork_preconnectedSpace B γ
    (ActualEndpoint.source_segment_geometry B hc) hinj hsimple L hL hlength a.val
  have hN : N.support = carrier B (clusterPrimitives B γ a.val) :=
    (clusterNetwork_support B γ (ActualEndpoint.source_segment_geometry B hc)
      hinj hsimple L hL hlength a.val).trans (clusterPrimitives_carrier B γ a.val).symm
  have hcard : 1 < (clusterPrimitives B γ a.val).card := by
    rw [clusterPrimitives_card B γ hinj]
    exact lt_of_lt_of_le (by decide : 1 < 2) a.property
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
  have htrace : ∀ c ∈ clusterPrimitives B γ a.val, B.curves.trace c ⊆ N.support := by
    intro c hc
    rw [hN]
    exact fun _ hp => mem_iUnion₂.mpr ⟨c, hc, hp⟩
  have hn := carrierDeckGroup_not_isCyclic_of_two_classes B.surface hc B.curves l N z hz
    x y hxy (htrace x hx) (htrace y hy)
  obtain ⟨s, hs, hsc⟩ := CarrierMonodromy.carrierDeckGroup_generators B.surface hc l N z hz
  exact ⟨hn, s, hs, hsc.trans (clusterNetwork_edges_le B γ
    (ActualEndpoint.source_segment_geometry B hc) hinj hsimple L hL hlength a.val)⟩

end WP.V5.Stage1.CarrierAxes
