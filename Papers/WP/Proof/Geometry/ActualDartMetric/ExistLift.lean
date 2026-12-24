import Papers.WP.Proof.Geometry.ActualDartMetric.NativeSide
import Papers.WP.Proof.Geometry.ActualRNRegion.OrbitSpace
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology Interval
namespace WP.V5.Stage1.DartMetric
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain

/-- A TRUE lift of every original native graph dart exists. Path lifting
uses the complete K-quotient; saturation then proves the actual closed core
domain condition and native projection equality. Q.project outside that
domain is never treated as a covering map. -/
theorem exists_nativeGraphDart_lift_at (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
    (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
    (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
    (hN : N.support=carrier B s) (hNon : 2 ≤ s.card ∨ ∃ gamma ∈ s,¬SimpleTrace B gamma)
    (d : NetworkDart N) (t0 : unitInterval) (x0 : ℍ)
    (hxD : x0 ∈ (CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon).model.surface.domain)
    (hxP : (CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon).model.surface.project x0=
      nativeGraphDart B hc l s z hz N hN hNon d t0) :
    ∃ g : C(unitInterval,ℍ),g t0=x0 ∧ ∀ t,
      g t ∈ (CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon).model.surface.domain ∧
      (CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon).model.surface.project (g t)=
        nativeGraphDart B hc l s z hz N hN hNon d t := by
  let _ : ContractibleSpace unitInterval :=
    (convex_Icc (𝕜:=ℝ) (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  let _ : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (𝕜:=ℝ) (0:ℝ) 1).locallyPathConnectedSpace
  let _ : DiscreteTopology l.group:=CoherentLift.source_lift_discrete B.surface l
  let _ : IsCancelSMul l.group ℍ:=CoherentLift.source_lift_free B.surface l
  let Q:=CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
  let F:=CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
  let K:=FiniteCut.pieceGroup l.group F z
  let C:=FiniteCut.pieceDomain l.group F z
  let A:=CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon
  let H:=RNRegion.actualCoreSpaceHomeomorph B hc l s z hz N hN hNon
  let q : C(unitInterval,Q.model.surface.Point) :=
    { toFun:=nativeGraphDart B hc l s z hz N hN hNon d
      continuous_toFun:=(CorePI1.actualCarrierPoint B hc l s z hz N hN hNon).continuous.comp
        (((dartPoint_continuous N).comp (continuous_const.prodMk continuous_id)).subtype_mk _) }
  let f : C(unitInterval,OrbitSurface K):=A.comp q
  have h0 : OrbitSurface.projection K x0=f t0 :=
    (CorePI1.actualFullOrbitMap_project B hc l s z hz N hN hNon x0 hxD).symm.trans (congrArg A hxP)
  obtain ⟨g,⟨hg0,hg⟩,_⟩ :=
    (Loops.projection_isQuotientCoveringMap K).isCoveringMap.existsUnique_continuousMap_lifts f t0 x0 h0
  have hinj : Function.Injective A := by
    intro p r hpr
    apply H.injective
    apply Subtype.ext
    exact hpr
  refine ⟨g,hg0,fun t=>?_⟩
  have himage : OrbitSurface.projection K (g t) ∈ imageDomain K C := by
    rw [show OrbitSurface.projection K (g t)=A (q t) from congrFun hg t]
    exact (H (q t)).property
  have hC : g t ∈ C := by
    rw [←preimage_imageDomain K C (FiniteCut.pieceDomain_invariant l.group F z)]
    exact himage
  have hdom : g t ∈ Q.model.surface.domain := hC
  refine ⟨hdom,?_⟩
  exact hinj ((CorePI1.actualFullOrbitMap_project B hc l s z hz N hN hNon (g t) hdom).trans
    (congrFun hg t))

/-- An unpointed true native edge lift exists as a direct consequence of
the pointed theorem and the SAME native source's surjectivity. -/
theorem exists_nativeGraphDart_lift (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
    (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
    (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
    (hN : N.support=carrier B s) (hNon : 2 ≤ s.card ∨ ∃ gamma ∈ s,¬SimpleTrace B gamma)
    (d : NetworkDart N) :
    ∃ g : C(unitInterval,ℍ),∀ t,
      g t ∈ (CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon).model.surface.domain ∧
      (CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon).model.surface.project (g t)=
        nativeGraphDart B hc l s z hz N hN hNon d t := by
  obtain ⟨x0,hxD,hxP⟩:=(CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon).model.surface.surjective_on_domain
    (nativeGraphDart B hc l s z hz N hN hNon d 0)
  obtain ⟨g,_hg0,hg⟩:=exists_nativeGraphDart_lift_at B hc l s z hz N hN hNon d 0 x0 hxD hxP
  exact ⟨g,hg⟩

/-- At any specified native-side point and actual sheet, the genuine lift is
ONE conjugated original primitive axis with the ORIGINAL affine dart
parameter, physical period and dx/y flux bounded by the original duration.
This concerns the graph side itself, not an RN boundary parametrization. -/
theorem exists_pointed_native_catalogue_dart_metric
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
    (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
    [PreconnectedSpace (WP.V5.Stage1.FinitePrimitive.catalogueNetwork B hc l s).support]
    (hNon : 2 ≤ s.card ∨ ∃ gamma ∈ s,¬SimpleTrace B gamma)
    (d : NetworkDart (WP.V5.Stage1.FinitePrimitive.catalogueNetwork B hc l s))
    (t0 : unitInterval) (x0 : ℍ)
    (hxD : x0 ∈ (CoreAmbientCut.actualCorePiece B hc l s z hz
      (WP.V5.Stage1.FinitePrimitive.catalogueNetwork B hc l s)
      (WP.V5.Stage1.FinitePrimitive.catalogueNetwork_support B hc l s) hNon).model.surface.domain)
    (hxP : (CoreAmbientCut.actualCorePiece B hc l s z hz
      (WP.V5.Stage1.FinitePrimitive.catalogueNetwork B hc l s)
      (WP.V5.Stage1.FinitePrimitive.catalogueNetwork_support B hc l s) hNon).model.surface.project x0=
      nativeGraphDart B hc l s z hz (WP.V5.Stage1.FinitePrimitive.catalogueNetwork B hc l s)
        (WP.V5.Stage1.FinitePrimitive.catalogueNetwork_support B hc l s) hNon d t0) :
    ∃ (g : C(unitInterval,ℍ)) (b : B.surface.Γ),
      g t0=x0 ∧
      (∀ t,g t ∈ (CoreAmbientCut.actualCorePiece B hc l s z hz
        (WP.V5.Stage1.FinitePrimitive.catalogueNetwork B hc l s)
        (WP.V5.Stage1.FinitePrimitive.catalogueNetwork_support B hc l s) hNon).model.surface.domain ∧
        (CoreAmbientCut.actualCorePiece B hc l s z hz
          (WP.V5.Stage1.FinitePrimitive.catalogueNetwork B hc l s)
          (WP.V5.Stage1.FinitePrimitive.catalogueNetwork_support B hc l s) hNon).model.surface.project (g t)=
            nativeGraphDart B hc l s z hz (WP.V5.Stage1.FinitePrimitive.catalogueNetwork B hc l s)
              (WP.V5.Stage1.FinitePrimitive.catalogueNetwork_support B hc l s) hNon d t) ∧
      (∀ t : unitInterval,g t=primitiveDartLift B.surface
        (WP.V5.Stage1.FinitePrimitive.catalogueNetwork B hc l s)
        (fun e=>sourceConjugateAxis B.surface (cataloguePrimitive B hc l s e) b) d t) ∧
      (sourceConjugateAxis B.surface (cataloguePrimitive B hc l s d.1) b).period=
        B.curves.length (WP.V5.Stage1.FinitePrimitive.catalogueTuple B s d.1.1) ∧
      |∫ t in (0 : ℝ)..1,
        (deriv (fun u : ℝ => (primitiveDartLift B.surface
          (WP.V5.Stage1.FinitePrimitive.catalogueNetwork B hc l s)
          (fun e=>sourceConjugateAxis B.surface (cataloguePrimitive B hc l s e) b) d u : ℂ)) t).re /
          (primitiveDartLift B.surface (WP.V5.Stage1.FinitePrimitive.catalogueNetwork B hc l s)
            (fun e=>sourceConjugateAxis B.surface (cataloguePrimitive B hc l s e) b) d t).im| ≤
        (WP.V5.Stage1.FinitePrimitive.catalogueNetwork B hc l s).finish d.1-
          (WP.V5.Stage1.FinitePrimitive.catalogueNetwork B hc l s).start d.1 := by
  obtain ⟨g,hg0,hg⟩:=exists_nativeGraphDart_lift_at B hc l s z hz
    (WP.V5.Stage1.FinitePrimitive.catalogueNetwork B hc l s)
    (WP.V5.Stage1.FinitePrimitive.catalogueNetwork_support B hc l s) hNon d t0 x0 hxD hxP
  obtain ⟨b,hb,hperiod,_hsmooth,_hspeed,hflux⟩:=
    native_catalogue_dart_has_physical_extension B hc l s z hz hNon d g
      (fun t=>(hg t).1) (fun t=>(hg t).2)
  exact ⟨g,b,hg0,hg,hb,hperiod,hflux⟩

end WP.V5.Stage1.DartMetric
