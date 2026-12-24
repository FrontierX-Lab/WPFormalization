import Papers.WP.Proof.Local.ActualCutFullSupport.Source
import Papers.WP.Proof.Local.ActualNativeCutFibre.Reference
import Papers.WP.Proof.Local.NativeCoreDeck.Geometry

/-! Genuine consumer: an actual full tuple on ANY selected finite-cut
core produces an original carrier and realizes its SAME unnormalized
signed source fibre, before every subsequent radius/order/read test. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.CutFullSupport
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift WP.V5.Local.SupportConjugation
open WP.V5.Local.BasedCarrier WP.V5.Local.FilledComponent WP.V5.Local.TupleAnnular WP.V5.Local.WordClusters
open WP.V5.Local.ClusterBoundaries WP.V5.Stage1.PositiveTupleSplit
open WP.V5.Local.NativeCoreDeck WP.V5.Local.SupportCosets
open WP.V5.ActualSignedFibre WP.V5.ActualCutFibre
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance fibreFullLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance fibreFullLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable (F:Finset (Classes.Primitive l.group))
  (hs:∀c∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd:∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z:ℍ) (hz:z∈FiniteCut.cutOpen l.group F) (SP:SupportingPieceClassics B hc)
local notation "HF"=>source_lift_finite_area B.surface hc l
local notation "S"=>FiniteCut.finiteCutQuotientSurface l.group HF F hs hd z hz
local notation "HN"=>actual_regularity (sourceGroup B.surface h) l F z HF hs hd hz
local notation "HC"=>native_is_core B hc h l F hs hd z hz

theorem full_original_carrier_signed_fibre {j₀:ℕ} (a:Fin j₀→PSL2)
    (ha:∀i,a i∈sourceDeck (S)) (hFull:wordHullFillsDomain (S) a) :
    ∃E:WordRootFamily (sourceGroup B.surface h) (shortBasedWords a),
      ∃t:SupportCluster B hc h (shortBasedWords a) E,
        filledInterior B hc h (shortBasedWords a) E SP t=actualImage B l F z ∧
        ∀(R:ℝ)(j:ℕ)(f:(Fin j→PSL2)→ℝ),
          signedFibre (nativeCore l.group HF F hs hd z hz HN HC) R j f=
            carrierFrameIntegral B hc h SP (shortBasedWords a) E t R j f:=by
  obtain ⟨E,t,ht⟩:=full_selects_original_carrier B hc h l F hs hd z hz SP a ha hFull
  obtain ⟨hzR,hsR,hdR,_⟩:=exists_reference_native_source B hc h (shortBasedWords a) E SP l t
  have hImage:(originalPiece B hc l F hs hd z hz).point ''
      intrinsicInterior (originalPiece B hc l F hs hd z hz).model=
        filledInterior B hc h (shortBasedWords a) E SP t:=
    (originalPiece_image B hc l F hs hd z hz).trans ht.symm
  refine ⟨E,t,ht,?_⟩
  intro R j f
  obtain ⟨hCoreF,hf⟩:=actual_source_fibre_eq_carrier B hc h (shortBasedWords a) E SP l t
    hzR hsR hdR F hs hd z hz hImage R j f
  exact hf
end WP.V5.CutFullSupport
