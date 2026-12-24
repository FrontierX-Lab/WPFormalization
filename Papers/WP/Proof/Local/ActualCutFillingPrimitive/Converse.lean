import Papers.WP.Proof.Local.ActualCutFillingPrimitive.Interior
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
attribute [local instance] cutDiscrete cutFree
variable (F:Finset (Classes.Primitive l.group))
  (hs:∀ c∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd:∀ c∈F,∀ d∈F,c≠d→Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z:ℍ) (hz:z∈cutOpen l.group F)
universe u0 v0 w0
open WP.External WP.V5.Local.WPSource WP.V5.Stage1.CarrierSourceExistence

/-- Full whole-curve semantic equivalence on EVERY actual native finite cut.
No ambient nonsimplicity, minimum, support equality or desired filling result
is supplied to the equivalence. The right hand side is the pure original
physical minimum predicate, rather than a classically chosen factory. -/
theorem sourcePiece_fullFilling_iff_minimum
    {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u0,v0} Psi}
    {H:HyperbolicCurveGeometry.{u0,v0,w0} G} {A:AmbientRealization H}
    {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
    (h:DeckRegularity B.surface) (alpha:(sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).model.curves.Primitive) :
    FullFilling (sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).model (sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).boundary alpha ↔
      ¬SimpleTrace B ((sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).primitiveProjection alpha) ∧
        MinimalCarrierImage B ((sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).primitiveProjection alpha)
          ((sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).point '' intrinsicInterior (sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).model) :=by
  constructor
  · intro hf
    obtain ⟨hn,_hI,hm⟩:=WP.V5.CutFillingCarrier.sourcePiece_fullFilling_carrier W0 B hc h l F hs hd z hz alpha hf
    exact ⟨hn,hm⟩
  · rintro ⟨hn,hm⟩
    let S:=(sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd))
    let Q:=WP.V5.Stage1.PrimitiveNetwork.actualNonsimpleSupport B hc l (S.primitiveProjection alpha) hn
    let RS:=WP.V5.Stage1.IntrinsicULift.sourcePiece_region B hc l
      (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)
      (RegionCompletion.intrinsicRegionData l.group F z hz hs hd (source_lift_finite_area B.surface hc l))
    let BS:=WP.V5.Stage1.IntrinsicULift.sourcePiece_boundaryData B hc l
      (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)
      (intrinsicBoundaryData l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)
    have hImage:Q.piece.point '' intrinsicInterior Q.piece.model=S.point '' intrinsicInterior S.model:=by
      apply Subset.antisymm
      · apply Q.minimal S RS BS
        intro delta hd0
        have he:delta=S.primitiveProjection alpha:=Finset.mem_singleton.mp hd0
        subst delta
        exact hm.1
      · exact hm.2 Q.piece Q.region Q.boundary (Q.contains _ (Finset.mem_singleton_self _))
    let S:=(sourcePiece B hc l (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd))
    let gamma:=S.primitiveProjection alpha
    let Q:=WP.V5.Stage1.PrimitiveNetwork.actualNonsimpleSupport B hc l gamma hn
    let z0:ℍ:=(B.curves.representative gamma).axis 0
    let hz0:=WP.V5.Stage1.PrimitiveNetwork.singleton_axis_point B gamma
    let Net:=WP.V5.Stage1.PrimitiveNetwork.actualPrimitiveNetwork B hc l gamma
    let :PreconnectedSpace Net.support:=WP.V5.Stage1.PrimitiveNetwork.actualPrimitiveNetwork_preconnected B hc l gamma
    let hNet:=WP.V5.Stage1.PrimitiveNetwork.actualPrimitiveNetwork_support_carrier B hc l gamma
    let hNon:2≤({gamma}:Finset B.curves.Primitive).card ∨
        ∃d∈({gamma}:Finset B.curves.Primitive),¬SimpleTrace B d:=
      Or.inr ⟨gamma,Finset.mem_singleton_self gamma,hn⟩
    let F0:=WP.V5.Stage1.CorePI1.actualBoundaryCut B hc l {gamma} z0 hz0 Net hNet hNon
    let hs0:=WP.V5.Stage1.CorePI1.actualBoundaryCut_simple B hc l {gamma} z0 hz0 Net hNet hNon
    let hd0:=WP.V5.Stage1.CorePI1.actualBoundaryCut_disjoint B hc l {gamma} z0 hz0 Net hNet hNon
    let hzCut:=WP.V5.Stage1.CorePI1.actualBoundaryCut_point B hc l {gamma} z0 hz0 Net hNet hNon
    let e:=WP.V5.ActualCutFibre.sourcePairCompletion B hc l F0 F hs0 hd0 hs hd z0 z hzCut hz hImage
    obtain ⟨beta,hBeta,hI,_hNe,_hPi,hFF⟩:=
      WP.V5.Stage1.PrimitiveFilling.actual_nonsimple_support_fullFilling B hc l gamma hn
    have hA:=sourcePiece_nonsimple_interior B hc l F hs hd z hz alpha hn
    have ht:=WP.V5.Stage1.PantsSupport.completion_trace e beta alpha hI hA hBeta
    exact WP.V5.Stage1.PantsSupport.fullFilling_of_homeomorph_trace e.point.toHomeomorph
      Q.piece.boundary S.boundary (WP.V5.Stage1.IntrinsicCompletion.slotEquiv e)
      (WP.V5.Stage1.IntrinsicCompletion.slotEquiv_trace e) beta alpha ht hFF

end WP.V5.CutFillingPrimitive
