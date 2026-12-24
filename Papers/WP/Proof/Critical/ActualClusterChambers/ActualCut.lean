import Papers.WP.Proof.Geometry.SourceLoopStraightening.Whole
import Papers.WP.Proof.Geometry.OriginalEndpointNetwork.Network
import Papers.WP.Proof.Critical.ShortConfigurationRecordingClusterNetworks
import Papers.WP.Proof.Topology.FiniteCyclicInterval

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.ActiveChambers
open Set
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortRegularNeighborhoodGeometry WP.External.ShortSupportingPieceGeometry
open WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint
open scoped Classical BigOperators

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) {r : ℕ}
  (γ : Fin r → B.curves.Primitive) (hinj : Function.Injective γ)
  (hsimple : ∀ i, SimpleTrace B (γ i)) (L : ℝ) (hL : 0 < L)
  (hlength : ∀ i, B.curves.length (γ i) ≤ L)

local notation "N" => ActualEndpoint.actualNetwork B hc γ hinj hsimple L hL hlength

/- This is actual regular-neighborhood DATA of the fixed physical tuple
network. Its realization is an explicit remaining ordinary topology task. -/
variable (D : NeighborhoodData (ActualEndpoint.actualNetwork B hc γ hinj hsimple L hL hlength))

local notation "C" => WP.Topology.FiniteCyclicInterval.classics
local notation "LS" => SourceLoops.sourceLoopStraightening B hc l

set_option maxHeartbeats 0 in
-- Normalizing the actual-network source arguments exceeds the default heartbeat limit.
/-- The source's geometric cut, constructed by true essential-loop
straightening plus the original isolated primitive curves. Normalizing the
actual-network and same-source proof arguments exceeds the default limit. -/
def actualCut : Finset B.curves.Primitive :=
  augmentedGeodesics B γ N D C hc LS

local notation "F" => actualCut B hc l γ hinj hsimple L hL hlength D

theorem tuple_trace_subset_network (i : Fin r) : B.curves.trace (γ i) ⊆ (N).support := by
  rw [ActualEndpoint.actualNetwork_support]
  exact subset_iUnion (fun i => B.curves.trace (γ i)) i

theorem actualCut_simple (δ : B.curves.Primitive) (hδ : δ ∈ F) : SimpleTrace B δ :=
  augmentedGeodesics_simple B γ N D C hc LS hsimple hδ

theorem actualCut_disjoint (δ ε : B.curves.Primitive)
    (hδ : δ ∈ F) (hε : ε ∈ F) (hne : δ ≠ ε) :
    Disjoint (B.curves.trace δ) (B.curves.trace ε) :=
  augmentedGeodesics_disjoint B γ N D C hc LS hsimple
    (tuple_trace_subset_network B hc γ hinj hsimple L hL hlength) hδ hε hne

theorem actualCut_card : (F).card ≤ 2 * recordingEdgeCap r L + r := by
  exact (augmentedGeodesics_card_le B γ N D C hc LS).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (ActualEndpoint.actualNetwork_edges_bound B hc γ hinj hsimple L hL hlength)) r)

theorem actualCut_length : (∑ δ ∈ F, B.curves.length δ) ≤ 3 * (r : ℝ) * L := by
  have hn := ActualEndpoint.actualNetwork_total_length_le B hc γ hinj hsimple L hL hlength
  have ht : (∑ i, B.curves.length (γ i)) ≤ (r : ℝ) * L := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlength i)
  have h := augmentedGeodesics_length_le B γ N D C hc LS hinj
  change (∑ δ ∈ F, B.curves.length δ) ≤ _ at h
  linarith

/-- Every whole active cluster avoids this actual straightened augmented cut.
No supporting-piece creator, minimality or recording is assumed. -/
theorem active_cluster_avoids_cut (a : ActiveCurveCluster B γ) :
    carrier B (clusterPrimitives B γ a.val) ⊆ (carrier B F)ᶜ := by
  rw [clusterPrimitives_carrier]
  intro p hp hq
  rcases mem_iUnion.mp hp with ⟨i, hp⟩
  rcases mem_iUnion.mp hp with ⟨hi, hp⟩
  rcases mem_iUnion.mp hq with ⟨δ, hq⟩
  rcases mem_iUnion.mp hq with ⟨hδ, hq⟩
  have hd := nonisolated_disjoint_augmented B γ N D C hc LS hinj hsimple
    (tuple_trace_subset_network B hc γ hinj hsimple L hL hlength)
    i (active_cluster_member_not_isolated B γ a i hi) hδ
  exact Set.disjoint_left.mp hd hp hq

end WP.V5.Stage1.ActiveChambers
