import Papers.WP.Proof.Geometry.ActualCutFillingCarrier.Source
import Papers.WP.Proof.Local.ActualNativeCutFibre.Completion
import Papers.WP.Proof.Geometry.ActualPrimitiveTraceFilling.ActualSingleCurve
import Papers.WP.Proof.Geometry.ActualPantsSupportIdentification.FillingTransport

/-! Primitive projection dictionary on EVERY literal original-source finite
cut component. No normalized word support, supplied primitive bijection,
FullFilling predicate or numerical count/area field is used as an input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.CutFillingPrimitive
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.OriginalBD FiniteCut.IntrinsicBoundary
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
  (l:SL2Lift (sourceDeck B.surface))
local instance cutDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance cutFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable (F:Finset (Classes.Primitive l.group))
  (hs:∀ c∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd:∀ c∈F,∀ d∈F,c≠d→Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z:ℍ) (hz:z∈cutOpen l.group F)
/-- Nonsimple ambient projection forces the ENTIRE actual intrinsic
trace into its genuine interior; formal boundary classes are exhausted. -/
theorem sourcePiece_nonsimple_interior (beta:(sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).model.curves.Primitive)
    (hns:¬SimpleTrace B ((sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).primitiveProjection beta)) :
    (sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).model.curves.trace beta⊆intrinsicInterior (sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).model :=by
  let Gamma:=pieceGroup l.group F z
  let C:=pieceDomain l.group F z
  let hf:=source_lift_finite_area B.surface hc l
  let B0:=borderedGeometry l.group F z hz hf hs hd
  have hn:¬Classes.trace Gamma beta.down⊆frontier (ConvexDomain.imageDomain Gamma C) := by
    intro hb
    let bclass:ConvexDomain.BoundaryPrimitiveClass Gamma C:=⟨beta.down,hb⟩
    let k:=ConvexDomain.boundaryClassComponent Gamma C (pieceDomain_invariant l.group F z)
      (pieceDomain_closed l.group F z) bclass
    let i:Fin B0.boundaries:=(IntrinsicBoundary.physicalIndex l.group F z hz hf hs hd).symm k
    have hec:IntrinsicBoundary.componentPrimitive l.group F z hz hs hd k=bclass := by
      apply ConvexDomain.boundaryClassComponent_injective Gamma C (pieceDomain_invariant l.group F z)
        (pieceDomain_closed l.group F z) (pieceDomain_locallyGeodesicBoundary l.group F hs hd z hz)
      exact IntrinsicBoundary.componentPrimitive_component l.group F z hz hs hd k
    have he: ((sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd))).boundary.curve i=beta := by
      apply ULift.ext
      change (IntrinsicBoundary.componentPrimitive l.group F z hz hs hd
        (IntrinsicBoundary.physicalIndex l.group F z hz hf hs hd i)).val=beta.down
      simpa only [i,Equiv.apply_symm_apply] using congrArg Subtype.val hec
    apply hns
    rw [←he]
    exact (sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).boundary_simple i
  have haxis:=interiorCutPrimitive_axis_subset l.group F z hz (⟨beta.down,hn⟩:InteriorCutPrimitive l.group F z)
  rintro p ⟨x,⟨t,rfl⟩,rfl⟩
  change ULift.up ((finiteCutQuotientSurface l.group hf F hs hd z hz).project
    ((Classes.representative Gamma beta.down).axis t))∈intrinsicInterior (liftBordered.{u,v} B0)
  apply (mem_liftInterior B0 _).mpr
  apply (IntrinsicBoundary.mem_intrinsicInterior l.group F z hz hf hs hd _).mpr
  have hpr : ((finiteCutQuotientSurface l.group hf F hs hd z hz).project
      ((Classes.representative Gamma beta.down).axis t)).val=
      OrbitSurface.projection Gamma ((Classes.representative Gamma beta.down).axis t) :=
    finiteCutQuotientSurface_project_value l.group hf F hs hd z hz
      ((Classes.representative Gamma beta.down).axis t)
      ((finiteCutAxis l.group hf F hs hd z hz beta.down).in_domain t)
  exact hpr.symm ▸ (show OrbitSurface.projection Gamma ((Classes.representative Gamma beta.down).axis t) ∈
    componentOrbitImage l.group F z from ⟨_,haxis (mem_range_self t),rfl⟩)

/-- A genuine interior-supported class is not a quotient frontier class. -/
theorem sourcePiece_nonboundary (gamma:(sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).model.curves.Primitive)
    (hInside:(sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).model.curves.trace gamma⊆intrinsicInterior (sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).model) :
    ¬Classes.trace (pieceGroup l.group F z) gamma.down⊆
      frontier (ConvexDomain.imageDomain (pieceGroup l.group F z) (pieceDomain l.group F z)) :=by
  let B0:=FiniteCut.OriginalBD.borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd
  let q:B0.surface.Point:=curveParam B0 gamma.down 0
  have hq:q∈B0.curves.trace gamma.down:=⟨_,mem_range_self 0,rfl⟩
  have hqi:=hInside (show ULift.up q ∈
      ((sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).model).curves.trace gamma from
    ⟨_,mem_range_self 0,rfl⟩)
  change ULift.up q∈intrinsicInterior (liftBordered.{u,v} B0) at hqi
  have hi: q.val∈FiniteCut.componentOrbitImage l.group F z:=
    (FiniteCut.IntrinsicBoundary.mem_intrinsicInterior l.group F z hz
      (source_lift_finite_area B.surface hc l) hs hd q).mp ((mem_liftInterior B0 q).mp hqi)
  have hr:q.val∈Classes.trace (FiniteCut.pieceGroup l.group F z) gamma.down:=
    (FiniteCut.finiteCutTrace_values l.group (source_lift_finite_area B.surface hc l) F hs hd z hz gamma.down).subset
      ⟨q,hq,rfl⟩
  intro hb
  have hfront:=hb hr
  have hinter: q.val∈interior (ConvexDomain.imageDomain (FiniteCut.pieceGroup l.group F z)
      (FiniteCut.pieceDomain l.group F z)):=
    (FiniteCut.componentOrbitImage_eq_domain_interior l.group F z hz).subset hi
  exact Set.disjoint_left.mp disjoint_interior_frontier hinter hfront

/-- Projection is injective on actual INTERIOR primitives only; repeated
ambient shadows of distinct boundary slots are deliberately retained. -/
theorem sourcePiece_projection_injOn_interior :
    InjOn (sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).primitiveProjection
      {a | (sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).model.curves.trace a⊆intrinsicInterior (sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).model} :=by
  intro a ha b hb he
  have ha0:=sourcePiece_nonboundary B hc l F hs hd z hz a ha
  have hb0:=sourcePiece_nonboundary B hc l F hs hd z hz b hb
  have he0:ambientPrimitiveImage l.group F z hz hs hd a.down=
      ambientPrimitiveImage l.group F z hz hs hd b.down:=
    (primitiveEquiv B.surface hc B.curves l).symm.injective he
  have hi:=ambientPrimitiveImage_interior_injective l.group F z hz hs hd
  have he1:=@hi ⟨a.down,ha0⟩ ⟨b.down,hb0⟩ he0
  apply ULift.ext
  exact congrArg Subtype.val he1

/-- Every original nonsimple class whose trace lies in this actual open
component has ONE actual interior primitive lift, with original class fixed. -/
theorem sourcePiece_unique_interior_lift (gamma:B.curves.Primitive)
    (hns:¬SimpleTrace B gamma)
    (hInside:B.curves.trace gamma⊆(sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).point '' intrinsicInterior (sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).model) :
    ∃!alpha:{a:(sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).model.curves.Primitive |
        (sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).model.curves.trace a⊆intrinsicInterior (sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).model},
      (sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).primitiveProjection alpha.val=gamma :=by
  obtain ⟨alpha,ha⟩:=(sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).lift_interior gamma hInside
  have hI:=sourcePiece_nonsimple_interior B hc l F hs hd z hz alpha (ha.symm ▸ hns)
  refine ⟨⟨alpha,hI⟩,ha,?_⟩
  intro beta hb
  apply Subtype.ext
  exact sourcePiece_projection_injOn_interior B hc l F hs hd z hz beta.property hI (hb.trans ha.symm)

end WP.V5.CutFillingPrimitive
