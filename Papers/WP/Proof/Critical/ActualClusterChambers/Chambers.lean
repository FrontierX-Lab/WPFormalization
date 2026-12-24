import Papers.WP.Proof.Critical.ActualClusterChambers.ActualCut
import Papers.WP.Proof.Geometry.ConnectedCutCarrier.CarrierMap

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.ActiveChambers
open Set
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortRegularNeighborhoodGeometry WP.External.ShortSupportingPieceGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel
open scoped Classical BigOperators

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) {r : ℕ}
  (γ : Fin r → B.curves.Primitive) (hinj : Function.Injective γ)
  (hsimple : ∀ i, SimpleTrace B (γ i)) (L : ℝ) (hL : 0 < L)
  (hlength : ∀ i, B.curves.length (γ i) ≤ L)

local instance : DiscreteTopology l.group :=
  WP.V5.Stage1.CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ :=
  WP.V5.Stage1.CoherentLift.source_lift_free B.surface l

local notation "N" => ActualEndpoint.actualNetwork B hc γ hinj hsimple L hL hlength
variable (D : NeighborhoodData (ActualEndpoint.actualNetwork B hc γ hinj hsimple L hL hlength)) (a : ActiveCurveCluster B γ)
local notation "F" => actualCut B hc l γ hinj hsimple L hL hlength D
local notation "K" => carrier B (clusterPrimitives B γ a.val)

/-- Genuine SAME-source creator for each whole active cluster. Actual RN data
are explicit; both LS and the endpoint/network geometry are proved outputs.
This generic cut chamber has only the honest 6rL perimeter bound. It is NOT
claimed as the paper's minimal filled support or sharp 2rL recording. -/
theorem exists_active_cluster_chamber :
    ∃ Q : IntrinsicPiece B, IntrinsicRegionData B Q ∧ IntrinsicBoundaryData B Q ∧
      K ⊆ Q.point '' intrinsicInterior Q.model ∧
      Q.model.boundaries ≤ 2 * (2 * recordingEdgeCap r L + r) ∧
      boundaryLength Q.boundary ≤ 6 * (r : ℝ) * L ∧
      (∃ σ : Fin Q.model.boundaries ↪ (F × Bool),
        ∀ j, (σ j).1.val = Q.primitiveProjection (Q.boundary.curve j) ∧
          Q.model.curves.length (Q.boundary.curve j) = B.curves.length (σ j).1.val) ∧
      ∃ f : C(K, Q.model.surface.Point),
        (∀ p, f p ∈ intrinsicInterior Q.model) ∧ (∀ p, Q.point (f p) = p.val) := by
  have hK : IsPreconnected K := clusterPrimitives_preconnected B γ a.val
  have hne : (K).Nonempty := by
    rw [clusterPrimitives_carrier]
    exact WP.FiniteIntersectionClusters.carrier_nonempty (traceFamily B γ)
      (fun i => primitive_trace_nonempty B (γ i)) a.val
  have havoid := active_cluster_avoids_cut B hc l γ hinj hsimple L hL hlength D a
  obtain ⟨p, hp⟩ := hne
  obtain ⟨z, _, hz⟩ := B.surface.surjective_on_domain p
  have hcut : z ∈ FiniteCut.cutOpen l.group
      (PrimitiveTransport.mappedFiniteCut B.surface hc B.curves l F) :=
    (ConnectedCut.source_projection_cutOpen_iff B hc l F z).mp (hz.symm ▸ havoid hp)
  have hs := actualCut_simple B hc l γ hinj hsimple L hL hlength D
  have hd : ∀ δ ∈ F, ∀ ε ∈ F, δ ≠ ε → Disjoint (B.curves.trace δ) (B.curves.trace ε) :=
    fun δ hδ ε hε hne => actualCut_disjoint B hc l γ hinj hsimple L hL hlength D δ ε hδ hε hne
  let Q := IntrinsicULift.sourceFiniteCutPiece B hc l F hs hd z hcut
  refine ⟨Q, IntrinsicULift.sourceFiniteCutPiece_region B hc l F hs hd z hcut,
    IntrinsicULift.sourceFiniteCutPiece_boundaryData B hc l F hs hd z hcut,
    ConnectedCut.preconnected_carrier_subset_piece B hc l F hs hd z hcut K hK havoid
      (hz.symm ▸ hp), ?_, ?_, ?_, ?_⟩
  · exact (ConnectedCut.sourcePiece_boundary_count B hc l F hs hd z hcut).trans
      (Nat.mul_le_mul_left 2 (actualCut_card B hc l γ hinj hsimple L hL hlength D))
  · have hq := ConnectedCut.sourcePiece_boundaryLength_le_twice_cut_length B hc l F hs hd z hcut
    have hf := actualCut_length B hc l γ hinj hsimple L hL hlength D
    change boundaryLength Q.boundary ≤ _ at hq
    linarith
  · refine ⟨ConnectedCut.sourceSideEmbedding B hc l F hs hd z hcut, fun j => ⟨?_, ?_⟩⟩
    · exact ConnectedCut.sourceSideEmbedding_class B hc l F hs hd z hcut j
    · exact ConnectedCut.sourceSideEmbedding_length B hc l F hs hd z hcut j
  · refine ⟨ConnectedCut.carrierLift B hc l F hs hd z hcut K hK havoid (hz.symm ▸ hp), ?_, ?_⟩
    · exact ConnectedCut.carrierLift_interior B hc l F hs hd z hcut K hK havoid (hz.symm ▸ hp)
    · exact ConnectedCut.carrierLift_ambient B hc l F hs hd z hcut K hK havoid (hz.symm ▸ hp)

end WP.V5.Stage1.ActiveChambers
