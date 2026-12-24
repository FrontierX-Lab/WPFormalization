import Papers.WP.Proof.Geometry.ActualNativeFaces.FinitePartition
import Papers.WP.Proof.Geometry.ActualNativeFaces.Types
import Papers.WP.Proof.Geometry.ActualTraceComponents.Whole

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

/-- The actual finite partition is converted to literal quotient components;
every partition identity here is discharged by the original SAME-graph theorems. -/
def cycleComponent
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (hC : SpineCollars D)
    (a : D.rotation.BoundaryCycle N) : (graphFaces B hc l s z hz N hN hNon) :=
  partitionComponent Jᶜ (tracePiece B hc l s z hz N hN hNon D hD hC)
    (tracePiece_subset_complement B hc l s z hz N hN hNon D hD hC)
    (tracePiece_nonempty B hc l s z hz N hN hNon D hD hC) a


theorem cycleComponent_region
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N) :
    (graphFaceRegion B hc l s z hz N hN hNon) (cycleComponent B hc l s z hz N hN hNon D hD hC a)=(tracePiece B hc l s z hz N hN hNon D hD hC) a :=
  partitionComponent_region Jᶜ (tracePiece B hc l s z hz N hN hNon D hD hC)
    (tracePiece_subset_complement B hc l s z hz N hN hNon D hD hC)
    (tracePiece_nonempty B hc l s z hz N hN hNon D hD hC)
    (fun i _p hp => connectedComponentIn_eq_tracePiece B hc l s z hz N hN hNon D hD hC i hp) a

theorem cycleComponent_injective
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (hC : SpineCollars D) :
    Function.Injective (cycleComponent B hc l s z hz N hN hNon D hD hC) :=
  partitionComponent_injective Jᶜ (tracePiece B hc l s z hz N hN hNon D hD hC)
    (tracePiece_subset_complement B hc l s z hz N hN hNon D hD hC)
    (tracePiece_nonempty B hc l s z hz N hN hNon D hD hC)
    (fun i _p hp => connectedComponentIn_eq_tracePiece B hc l s z hz N hN hNon D hD hC i hp)
    (tracePiece_pairwise_disjoint B hc l s z hz N hN hNon D hD hC)

theorem cycleComponent_surjective
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (hC : SpineCollars D) :
    Function.Surjective (cycleComponent B hc l s z hz N hN hNon D hD hC) :=
  partitionComponent_surjective Jᶜ (tracePiece B hc l s z hz N hN hNon D hD hC)
    (tracePiece_subset_complement B hc l s z hz N hN hNon D hD hC)
    (tracePiece_nonempty B hc l s z hz N hN hNon D hD hC)
    (fun i _p hp => connectedComponentIn_eq_tracePiece B hc l s z hz N hN hNon D hD hC i hp)
    (tracePiece_iUnion B hc l s z hz N hN hNon D hD hC)

/-- Complete original-cycle/actual-face bijection. -/
def cycleFaceEquiv
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (hC : SpineCollars D) : D.rotation.BoundaryCycle N ≃ (graphFaces B hc l s z hz N hN hNon) :=
  Equiv.ofBijective (cycleComponent B hc l s z hz N hN hNon D hD hC)
    ⟨cycleComponent_injective B hc l s z hz N hN hNon D hD hC,
      cycleComponent_surjective B hc l s z hz N hN hNon D hD hC⟩

@[simp] theorem cycleFaceEquiv_apply
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N) :
    cycleFaceEquiv B hc l s z hz N hN hNon D hD hC a=
      cycleComponent B hc l s z hz N hN hNon D hD hC a := rfl

theorem face_region_eq_tracePiece
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (hC : SpineCollars D) (c : (graphFaces B hc l s z hz N hN hNon)) :
    (graphFaceRegion B hc l s z hz N hN hNon) c=(tracePiece B hc l s z hz N hN hNon D hD hC) ((cycleFaceEquiv B hc l s z hz N hN hNon D hD hC).symm c) := by
  simpa only [←cycleFaceEquiv_apply,Equiv.apply_symm_apply] using
    cycleComponent_region B hc l s z hz N hN hNon D hD hC
      ((cycleFaceEquiv B hc l s z hz N hN hNon D hD hC).symm c)

end WP.V5.Stage1.NativeFaces
