import Papers.WP.Proof.Local.CarrierCut.Fibre
import Papers.WP.Proof.Local.ActualNativeCutFibre.Constructed
import Papers.WP.Proof.Local.SupportCreator.SignedTransfer

/-! Actual source I_f consumer. The first source surface is the literal
ULift of the already proved real finite-cut factory, with identical actual
PSL group/domain. Core identification and source fibre equality are produced,
not extra assumptions on the original carrier. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
universe u v w z
open Set MeasureTheory
open scoped Classical BigOperators UpperHalfPlane MatrixGroups
namespace WP.V5.CarrierCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicBoundaryGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.JointSupport
open WP.V5.Local.WordLines WP.V5.Local.BorderedSource WP.V5.ActualSignedFibre
open WP.V5.Local.BasedCarrier WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries
open WP.V5.Local.FilledComponent WP.V5.Local.FixedTuple WP.V5.Local.SupportConjugation
open WP.V5.Local.CarrierIntegrability WP.V5.Stage1.PositiveTupleSplit
open WP.V5.Stage1 WP.V5.Stage1.FinitePrimitive WP.V5.ActualCutFibre WP.V5.SupportCreator
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.IntrinsicBoundary

section Constructed
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
  (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
  (s : SupportCluster B hc h W D)
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
local notation "SP" => originalSupportingPieces B hc l
local notation "Q" => SupportingPieceData.piece (clusterSupport B hc h W D SP s.val s.property)
local notation "F₀" => clusterCurves B hc h W D s.val
local notation "hn" => clusterCurves_nonempty B hc h W D s.val
local notation "N" => catalogueNetwork B hc l F₀
local instance : PreconnectedSpace (N).support :=
  catalogueNetwork_preconnected B hc l F₀ (clusterCurves_preconnected B hc h W D s.val)
local notation "z₀" => catalogueBasepoint B F₀ hn
local notation "hz₀" => catalogueBasepoint_mem B F₀ hn
local notation "hN" => catalogueNetwork_support B hc l F₀
local notation "F" => CorePI1.actualBoundaryCut B hc l F₀ z₀ hz₀ N hN s.property
local notation "hs" => CorePI1.actualBoundaryCut_simple B hc l F₀ z₀ hz₀ N hN s.property
local notation "hd" => CorePI1.actualBoundaryCut_disjoint B hc l F₀ z₀ hz₀ N hN s.property
local notation "hz" => CorePI1.actualBoundaryCut_point B hc l F₀ z₀ hz₀ N hN s.property
local notation "HF" => CoherentLift.source_lift_finite_area B.surface hc l
local notation "PF" => intrinsicPiece l.group F z₀ hz HF hs hd

/-- The genuine constructed carrier has the normal source-core data and
its actual source quotient I_f is exactly the original carrierFrameIntegral.
Those witnesses are selected before ALL radii/orders/real tests. -/
theorem constructed_source_fibre_dictionary :
    ∃ (hQ : DeckRegularity (Q).model.surface)
      (hCoreQ : (Q).model.surface.domain=CoreCover.coreDomain (sourceDeck (Q).model.surface))
      (_hiQ : (interior (Q).model.surface.domain).Nonempty),
      (∀v∈(Q).model.surface.domain,
        (Q).point ((Q).model.surface.project v)=B.surface.project v) ∧
      ∀ (R0 : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ),
        (∫ fr,signedQuotientTupleSum (sourceGroup (Q).model.surface hQ) R0 j
          (relativeCoreSubset (Q).model.surface (sourceGroup (Q).model.surface hQ) j)
          (relativeCoreSubset_invariant (Q).model.surface hQ hCoreQ
            (sourceGroup (Q).model.surface hQ) rfl j) f fr
            ∂frameMeasure (sourceGroup (Q).model.surface hQ))=
          carrierFrameIntegral B hc h SP W D s R0 j f := by
  obtain ⟨hCorePF,_⟩:=constructed_cluster_signed_fibre B hc h W D SP l s 0 0 (fun _=>0)
  let hPF:=actual_regularity (sourceGroup B.surface h) l F z₀ HF hs hd hz
  let hQ : DeckRegularity (Q).model.surface := ⟨hPF.discrete,hPF.torsionFree⟩
  have hCoreQ : (Q).model.surface.domain=CoreCover.coreDomain (sourceDeck (Q).model.surface) := hCorePF
  have hiQ : (interior (Q).model.surface.domain).Nonempty :=
    pieceDomain_interior_nonempty l.group F z₀ hz
  refine ⟨hQ,hCoreQ,hiQ,?_,?_⟩
  · intro v hv
    exact CorePI1.actualPiecePoint_project B hc l F₀ z₀ hz₀ N hN s.property v hv
  · intro R0 j f
    obtain ⟨hCorePF',he⟩:=constructed_cluster_signed_fibre B hc h W D SP l s R0 j f
    exact (signedFibre_eq_source_integral (Q).model.surface hQ hCoreQ hiQ R0 j f).symm.trans he

end Constructed

/-- A nonzero ORIGINAL bounded-window carrier fibre is represented on an
actual ordered boundary cut with a PRODUCED full physical box. For the SAME
selected component, existing normal oriented/core data identify its actual
represented signed fibre with the original I_f. No original native core,
same-image equation, star or physical box is an input to this statement. -/
theorem nonzero_original_carrier_selected_fibre_box
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) {g n : ℕ}
    (X : G.Moduli g n (fun _=>0)) (h : DeckRegularity (A.model g n X).surface)
    (l : SL2Lift (sourceDeck (A.model g n X).surface))
    (SP : SupportingPieceClassics (A.model g n X) (AC.complete_domain g n X))
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup (A.model g n X).surface h) W)
    (s : SupportCluster (A.model g n X) (AC.complete_domain g n X) h W D)
    (R0 : ℝ) (hR : 0≤R0) (j : ℕ) (_hj : 1≤j)
    (f : WP.V5.Local.TupleIntegral.WindowTuple R0 j→ℝ) (hf : Measurable f)
    (C0 : ℝ) (hC0 : 0≤C0) (hfC : ∀a,|f a|≤C0)
    (hnonzero : carrierFrameIntegral (A.model g n X) (AC.complete_domain g n X) h SP W D s
      R0 j (WP.V5.Local.TupleIntegral.extendWindowTest f)≠0) :
    let Y:=filledInterior (A.model g n X) (AC.complete_domain g n X) h W D SP s
    ∃ Q : IntrinsicPiece (A.model g n X),
      ∃ _QD : IntrinsicRegionData (A.model g n X) Q,
      ∃ _BD : IntrinsicBoundaryData (A.model g n X) Q,
      Y=Q.point '' intrinsicInterior Q.model ∧
      boundaryLength Q.boundary≤windowPerimeterBudget R0 j ∧
      ∃ κ : Fin (boundaryCatalogue (A.model g n X) Q).card→H.Primitive g n X,
        ∃ o : T.Orbit g n (boundaryCatalogue (A.model g n X) Q).card,
          ∃ ho : T.orbitMem o X κ,
          (∑e,H.length (κ e))≤windowPerimeterBudget R0 j ∧
          (fun e=>H.length (κ e))∈WP.Critical.cutLengthBox _ (windowPerimeterBudget R0 j) ∧
          (∀i:Fin Q.model.boundaries,∃!e,
            A.primitiveEquiv g n X (κ e)=Q.primitiveProjection (Q.boundary.curve i)) ∧
          (∀e,∃i:Fin Q.model.boundaries,
            A.primitiveEquiv g n X (κ e)=Q.primitiveProjection (Q.boundary.curve i)) ∧
          ∀ C : CutComponentRealization A T o X κ ho,
            ∀ _CD : ∀c,IntrinsicRegionData (A.model g n X) (C.piece c),
            ∃ c : Fin (T.cut o).components,
              Y=(C.piece c).point '' intrinsicInterior (C.piece c).model ∧
              (C.piece c).model.negativeEuler=Q.model.negativeEuler ∧
              (∀e,∃b:Fin 2,(T.cut o).edgeVertex (e,b)=c) ∧
              ∀ (aC : PSL2)
                (_hpC : ∀v∈(C.piece c).model.surface.domain,
                  (C.piece c).point ((C.piece c).model.surface.project v)=
                    (A.model g n X).surface.project (aC • v))
                (Gamma : CoreGroup) (_coreC : CoreCoordinateRealization (C.piece c).model.surface Gamma.val),
                carrierFrameIntegral (A.model g n X) (AC.complete_domain g n X) h SP W D s
                  R0 j (WP.V5.Local.TupleIntegral.extendWindowTest f)=
                    signedFibre Gamma R0 j (WP.V5.Local.TupleIntegral.extendWindowTest f) := by
  let B:=A.model g n X
  let hc:=AC.complete_domain g n X
  let ff:=WP.V5.Local.TupleIntegral.extendWindowTest f
  have hfMeas : Measurable ff:=WP.V5.Local.TupleIntegral.measurable_extendWindowTest f hf
  have hff : ∀a,|ff a|≤C0 := by
    intro a
    simpa only [Real.norm_eq_abs] using WP.V5.Local.TupleIntegral.extendWindowTest_bound f C0 hC0
      (fun t=>by simpa only [Real.norm_eq_abs] using hfC t) a
  have hbudget : BoundedSupportImage B hc h l R0 j (filledInterior B hc h W D SP s) := by
    by_contra hbad
    exact hnonzero (carrier_signed_zero_outside_budget B hc h l SP W D s R0 hR j hbad ff hfMeas).2
  obtain ⟨V,E,t,hY,hperim⟩:=hbudget
  let Q:=clusterSupport B hc h V E (originalSupportingPieces B hc l) t.val t.property
  have hneQ:=supportingPiece_image_nonempty B _ (clusterCurves_nonempty B hc h V E t.val) Q
  obtain ⟨hQ,hCoreQ,_hiQ,hpQ,hSigned⟩:=constructed_source_fibre_dictionary B hc h l V E t
  have hpQ' : ∀v∈Q.piece.model.surface.domain,
      Q.piece.point (Q.piece.model.surface.project v)=B.surface.project ((1:PSL2) • v) := by
    intro v hv
    rw [one_smul]
    exact hpQ v hv
  obtain ⟨κ,o,ho,hlen,hslots,hedges,hC⟩:=exists_selected_source_fibre_record
    A T AC X Q.piece Q.region Q.boundary hneQ hQ hCoreQ 1 hpQ'
  have hsum:=hlen.trans hperim
  refine ⟨Q.piece,Q.region,Q.boundary,hY,hperim,κ,o,ho,hsum,
    cut_lengths_mem_box_of_sum κ _ hsum,hslots,hedges,?_⟩
  intro C CD
  obtain ⟨c,hcC,_⟩:=hC C CD
  refine ⟨c,⟨hY.trans hcC.1,hcC.2.1,hcC.2.2.1,?_⟩⟩
  intro aC hpC Gamma coreC
  have hactual:=(hcC.2.2.2 aC hpC Gamma coreC R0 j ff).1
  calc
    _ = carrierFrameIntegral B hc h (originalSupportingPieces B hc l) V E t R0 j ff :=
      carrier_signed_cross_creator B hc h l SP (originalSupportingPieces B hc l)
        W V D E s t hY R0 hR j ff hfMeas C0 hff
    _ = _ := (hSigned R0 j ff).symm.trans hactual

end WP.V5.CarrierCut
