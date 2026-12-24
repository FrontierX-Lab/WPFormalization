import Papers.WP.Proof.Critical.ActualRecording.FiniteCutPantsTopology
import Papers.WP.Proof.Geometry.IntrinsicUniverseLift.Factory

/-! Boundary-aware transport on the SAME constructed ULift/source model.
No arbitrary ambient shadow or numeric BorderedGeometry is a pants model. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.NonPantsTypes
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.PantsCluster
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge

theorem liftBordered_hasPantsTopology_iff (B : BorderedGeometry.{0,0}) :
    HasPantsTopology (IntrinsicULift.liftBordered.{u,v} B) ↔ HasPantsTopology B := by
  constructor
  · rintro ⟨e,he⟩
    refine ⟨(IntrinsicULift.pointEquiv.{u} B.surface.Point).symm.toHomeomorph.trans e,?_⟩
    intro p
    have hmem : (ULift.up p : ULift.{u} B.surface.Point) ∈
        intrinsicBoundary (IntrinsicULift.liftBordered.{u,v} B) ↔ p ∈ intrinsicBoundary B := by
      rw [IntrinsicULift.liftBoundarySet]
      simp only [Set.mem_image,ULift.up_inj,exists_eq_right]
    exact hmem.symm.trans (he (ULift.up p))
  · rintro ⟨e,he⟩
    refine ⟨(IntrinsicULift.pointEquiv.{u} B.surface.Point).toHomeomorph.trans e,?_⟩
    intro p
    have hmem : p ∈ intrinsicBoundary (IntrinsicULift.liftBordered.{u,v} B) ↔
        p.down ∈ intrinsicBoundary B := by
      rw [IntrinsicULift.liftBoundarySet]
      exact ⟨fun h => by obtain ⟨q,hq,heq⟩ := h;simpa only [←heq] using hq,
        fun h => ⟨p.down,h,ULift.up_down p⟩⟩
    exact hmem.trans (he p.down)

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
local notation "SLB" => WP.Geometry.HyperbolicModel.CompleteFiniteType.completeBorderedGeometry l.group
  (CoherentLift.source_lift_finite_area B.surface hc l)

theorem sourcePiece_hasPantsTopology_iff (P : IntrinsicPiece SLB) :
    HasPantsTopology (IntrinsicULift.sourcePiece B hc l P).model ↔ HasPantsTopology P.model :=
  liftBordered_hasPantsTopology_iff P.model

theorem source_finitecut_hasPantsTopology
    (F : Finset (Classes.Primitive l.group)) (z : ℍ) (hz : z ∈ FiniteCut.cutOpen l.group F)
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (hg : (IntrinsicULift.sourcePiece B hc l (FiniteCut.IntrinsicBoundary.intrinsicPiece l.group F z hz
      (CoherentLift.source_lift_finite_area B.surface hc l) hs hd)).model.genus=0)
    (hn : (IntrinsicULift.sourcePiece B hc l (FiniteCut.IntrinsicBoundary.intrinsicPiece l.group F z hz
      (CoherentLift.source_lift_finite_area B.surface hc l) hs hd)).model.cusps=2)
    (hb : (IntrinsicULift.sourcePiece B hc l (FiniteCut.IntrinsicBoundary.intrinsicPiece l.group F z hz
      (CoherentLift.source_lift_finite_area B.surface hc l) hs hd)).model.boundaries=1) :
    HasPantsTopology (IntrinsicULift.sourcePiece B hc l (FiniteCut.IntrinsicBoundary.intrinsicPiece l.group F z hz
      (CoherentLift.source_lift_finite_area B.surface hc l) hs hd)).model := by
  apply (sourcePiece_hasPantsTopology_iff B hc l _).mpr
  exact actual_finitecut_hasPantsTopology l.group F z hz
    (CoherentLift.source_lift_finite_area B.surface hc l) hs hd hg hn hb

end WP.V5.Stage1.NonPantsTypes
