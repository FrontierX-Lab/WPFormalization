import Papers.WP.Proof.Geometry.ActualNativeFaces.Models
import Papers.WP.Proof.Critical.ShortConfigurationDartCounts

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.NativeFaces
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint
open StrongTrace TraceComponents

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support=carrier B s) (hNon : 2 ≤ s.card ∨ ∃γ ∈ s,¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "J" => nativeGraph B hc l s z hz N hN hNon
variable (D : NeighborhoodData N)


/-- Actual connected faces are finite because the original finite rotation
cycles label them bijectively. No finite-face datum is assumed. -/
theorem faces_finite
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (hC : SpineCollars D) : Finite (graphFaces B hc l s z hz N hN hNon) :=
  Finite.of_equiv (D.rotation.BoundaryCycle N) (cycleFaceEquiv B hc l s z hz N hN hNon D hD hC)

theorem faces_countable
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (hC : SpineCollars D) : Countable (graphFaces B hc l s z hz N hN hNon) := by
  let _ : Finite (graphFaces B hc l s z hz N hN hNon) := faces_finite B hc l s z hz N hN hNon D hD hC
  infer_instance

/-- Every face consumes at least one of the ORIGINAL directed graph sides. -/
theorem face_count_le_two_edges
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (hC : SpineCollars D) : Nat.card (graphFaces B hc l s z hz N hN hNon) ≤ 2*Nat.card N.Edge := by
  rw [←Nat.card_congr (cycleFaceEquiv B hc l s z hz N hN hNon D hD hC)]
  exact D.rotation.boundaryCycle_card_le N

/-- The original dart/cycle map transported to the ACTUAL component, retaining
all side multiplicities even when ambient geodesic classes coincide. -/
def dartFace
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (hC : SpineCollars D)
    (d : NetworkDart N) : (graphFaces B hc l s z hz N hN hNon) :=
  cycleFaceEquiv B hc l s z hz N hN hNon D hD hC (D.rotation.dartCycle N d)

theorem dartFace_mem_iff
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (hC : SpineCollars D) (d : NetworkDart N) (c : (graphFaces B hc l s z hz N hN hNon)) :
    dartFace B hc l s z hz N hN hNon D hD hC d=c ↔
      d ∈ D.rotation.cycleDarts N ((cycleFaceEquiv B hc l s z hz N hN hNon D hD hC).symm c) := by
  rw [D.rotation.mem_cycleDarts]
  exact (Equiv.eq_symm_apply (cycleFaceEquiv B hc l s z hz N hN hNon D hD hC)).symm

/-- The dart partition is complete and unique on actual faces, not just on
an auxiliary cycle type. -/
theorem dartFace_unique
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (hC : SpineCollars D) (d : NetworkDart N) :
    ∃! c : (graphFaces B hc l s z hz N hN hNon), d ∈ D.rotation.cycleDarts N
      ((cycleFaceEquiv B hc l s z hz N hN hNon D hD hC).symm c) := by
  refine ⟨dartFace B hc l s z hz N hN hNon D hD hC d,?_,?_⟩
  · exact (dartFace_mem_iff B hc l s z hz N hN hNon D hD hC d _).mp rfl
  · intro c hc'
    exact ((dartFace_mem_iff B hc l s z hz N hN hNon D hD hC d c).mpr hc').symm

/-- The EXACT twice-total original side weight, reindexed over actual
connected faces. This is a side-count identity, not an area inequality. -/
theorem sum_actual_face_side_weights
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (hC : SpineCollars D) (w : N.Edge → ℝ) :
    let _ : Fintype (graphFaces B hc l s z hz N hN hNon) := Fintype.ofEquiv (D.rotation.BoundaryCycle N)
      (cycleFaceEquiv B hc l s z hz N hN hNon D hD hC)
    (∑ c : (graphFaces B hc l s z hz N hN hNon), ∑ d ∈ D.rotation.cycleDarts N
      ((cycleFaceEquiv B hc l s z hz N hN hNon D hD hC).symm c), w d.1) =
      2*∑ e : N.Edge,w e := by
  let _ : Fintype (graphFaces B hc l s z hz N hN hNon) := Fintype.ofEquiv (D.rotation.BoundaryCycle N)
    (cycleFaceEquiv B hc l s z hz N hN hNon D hD hC)
  calc
    (∑ c : (graphFaces B hc l s z hz N hN hNon), ∑ d ∈ D.rotation.cycleDarts N
        ((cycleFaceEquiv B hc l s z hz N hN hNon D hD hC).symm c),w d.1) =
        ∑ a : D.rotation.BoundaryCycle N, ∑ d ∈ D.rotation.cycleDarts N a,w d.1 := by
      simpa only [Equiv.symm_apply_apply] using
        ((cycleFaceEquiv B hc l s z hz N hN hNon D hD hC).sum_comp
          (fun c : (graphFaces B hc l s z hz N hN hNon) => ∑ d ∈ D.rotation.cycleDarts N
            ((cycleFaceEquiv B hc l s z hz N hN hNon D hD hC).symm c),w d.1)).symm
    _ = _ := D.rotation.sum_boundary_weights N w

end WP.V5.Stage1.NativeFaces
