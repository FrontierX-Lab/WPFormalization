import Papers.WP.Proof.Geometry.ActualNativeFaces.Sides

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
variable (D : NeighborhoodData N)


/-- Every point of the original inward half-collar labelled by a dart's
cycle belongs to that actual connected face. This supplies topological side
incidence, without claiming a metric or limiting edge parametrization. -/
theorem innerCollar_in_dartFace
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (hC : SpineCollars D)
    (d : NetworkDart N) (t : LoopCircle) (r : Ici (0 : ℝ)) :
    innerCollar B hc l s z hz N hN hNon D hD hC (D.rotation.dartCycle N d) (t,r) ∈
      graphFaceRegion B hc l s z hz N hN hNon (dartFace B hc l s z hz N hN hNon D hD hC d) := by
  rw [dartFace,cycleFaceEquiv_apply,cycleComponent_region]
  exact Or.inr ⟨(t,r),rfl⟩

/-- A literal original dart-interval boundary point is the ZERO point of
its SAME original cycle's actual face collar. No anonymous replacement
circle, new edge identification or metric speed field is introduced. -/
theorem dart_boundary_has_face_collar
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (hC : SpineCollars D)
    (d : NetworkDart N) (t : unitInterval) :
    ∃ theta : LoopCircle,
      (RNRegion.nativeBoundaryHomeomorph B hc l s z hz N hN hNon D hD
        (Quot.mk _ (d,t))).val.val =
        innerCollar B hc l s z hz N hN hNon D hD hC (D.rotation.dartCycle N d)
          (theta,⟨0,by simp⟩) ∧
      ∀ r : Ici (0 : ℝ),
        innerCollar B hc l s z hz N hN hNon D hD hC (D.rotation.dartCycle N d) (theta,r) ∈
          graphFaceRegion B hc l s z hz N hN hNon (dartFace B hc l s z hz N hN hNon D hD hC d) := by
  let a:=D.rotation.dartCycle N d
  let w : BoundaryWalkSpace N D.rotation:=Quot.mk _ (d,t)
  let u : BoundaryCycleSpace N D.rotation a:=⟨w,rfl⟩
  let E:=cycleCircleHomeomorph N D.rotation WP.Topology.FiniteCyclicInterval.classics a
  let theta:=E.symm u
  have htheta : cycleCircleMap N D.rotation WP.Topology.FiniteCyclicInterval.classics a theta=w :=
    congrArg Subtype.val (E.apply_symm_apply u)
  refine ⟨theta,?_,fun r=>innerCollar_in_dartFace B hc l s z hz N hN hNon D hD hC d theta r⟩
  change (RNRegion.nativeBoundaryHomeomorph B hc l s z hz N hN hNon D hD w).val.val=
    (nativeCycleSpineHomeomorph B hc l s z hz N hN hNon D hD hC ((a,theta),⟨0,by simp⟩)).val.val
  rw [nativeCycleSpineHomeomorph_zero]
  change (RNRegion.nativeBoundaryHomeomorph B hc l s z hz N hN hNon D hD w).val.val=
    (RNRegion.nativeBoundaryHomeomorph B hc l s z hz N hN hNon D hD
      (cycleCircleMap N D.rotation WP.Topology.FiniteCyclicInterval.classics a theta)).val.val
  rw [htheta]

end WP.V5.Stage1.NativeFaces
