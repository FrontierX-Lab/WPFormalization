import Papers.WP.Proof.Critical.ActualSupportEuler.Budget

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.SupportEuler
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortFundamentalGroupGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel
open WP.Critical.ShortConfiguration

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) {r : ℕ} (γ : Fin r → B.curves.Primitive)
  (hinj : Function.Injective γ) (hsimple : ∀ i, SimpleTrace B (γ i))
  (L : ℝ) (hL : 0 < L) (hlength : ∀ i, B.curves.length (γ i) ≤ L)
  (a : ActiveCurveCluster B γ)
local notation "Q" => SupportingPieceData.piece (CoreAmbientCut.activeClusterSupportingPieceData B hc l
  γ hinj hsimple L hL hlength a)
local notation "N" => CarrierAxes.actualClusterNetwork B hc γ hinj hsimple L hL hlength a.val

/-- Actual surface-generator semantics for the SAME active cluster piece.
All normal source, carrier and basepoint choices agree with its creator. -/
theorem activeCluster_surfaceClassics : SurfaceFundamentalGroupClassics (Q).model := by
  let N₀ := CarrierAxes.actualClusterNetwork B hc γ hinj hsimple L hL hlength a.val
  let : PreconnectedSpace N₀.support := clusterNetwork_preconnectedSpace B γ
    (ActualEndpoint.source_segment_geometry B hc) hinj hsimple L hL hlength a.val
  have hN : N₀.support = carrier B (clusterPrimitives B γ a.val) :=
    (clusterNetwork_support B γ (ActualEndpoint.source_segment_geometry B hc)
      hinj hsimple L hL hlength a.val).trans (clusterPrimitives_carrier B γ a.val).symm
  have hNE := clusterNetwork_support_nonempty B γ
    (ActualEndpoint.source_segment_geometry B hc) hinj hsimple L hL hlength a.val
  let p := hNE.choose
  have hp : p ∈ N₀.support := hNE.choose_spec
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
  exact actualCorePiece_surfaceClassics B hc l (clusterPrimitives B γ a.val) z hz N₀ hN hNon

/-- The complete actual active-cluster topology budget, with the source's
unchanged r,L edge cap. Neither SF nor carrier surjectivity is a premise. -/
theorem activeCluster_negativeEuler_le : (Q).model.negativeEuler ≤ recordingEdgeCap r L := by
  let : PreconnectedSpace (N).support := clusterNetwork_preconnectedSpace B γ
    (ActualEndpoint.source_segment_geometry B hc) hinj hsimple L hL hlength a.val
  obtain ⟨p, hp⟩ := clusterNetwork_support_nonempty B γ
    (ActualEndpoint.source_segment_geometry B hc) hinj hsimple L hL hlength a.val
  exact (supporting_piece_negativeEuler_le (Q) (N)
    (activeCluster_surfaceClassics B hc l γ hinj hsimple L hL hlength a)
    (CorePI1.activeClusterSupportingCarrierRealization B hc l γ hinj hsimple L hL hlength a)
    ⟨p, hp⟩).trans (clusterNetwork_edges_le B γ
      (ActualEndpoint.source_segment_geometry B hc) hinj hsimple L hL hlength a.val)

/-- Actual geometric genus, cusps and FORMAL boundary sides of the SAME
piece have bounded total complexity. Formal sides are not deduplicated. -/
theorem activeCluster_complexity_le :
    2 * (Q).model.genus + (Q).model.cusps + (Q).model.boundaries ≤ recordingEdgeCap r L + 2 := by
  have h := activeCluster_negativeEuler_le B hc l γ hinj hsimple L hL hlength a
  have he := (Q).model.euler_eq
  omega

/-- The bound is simultaneous over all actual active clusters, whose
number is already proved at most the original tuple cardinality r. -/
theorem activeClusters_total_negativeEuler_le :
    (∑ c : ActiveCurveCluster B γ,
      (CoreAmbientCut.activeClusterSupportingPieceData B hc l
        γ hinj hsimple L hL hlength c).piece.model.negativeEuler) ≤ r * recordingEdgeCap r L := by
  calc
    _ ≤ ∑ _c : ActiveCurveCluster B γ, recordingEdgeCap r L :=
      Finset.sum_le_sum fun c _ => activeCluster_negativeEuler_le B hc l γ hinj hsimple L hL hlength c
    _ = Fintype.card (ActiveCurveCluster B γ) * recordingEdgeCap r L := by simp
    _ ≤ r * recordingEdgeCap r L := Nat.mul_le_mul_right _ (ActiveCurveCluster.card_le B γ)

end WP.V5.Stage1.SupportEuler
