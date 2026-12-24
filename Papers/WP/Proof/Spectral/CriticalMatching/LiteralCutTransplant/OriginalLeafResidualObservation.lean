import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.ResidualObservationFamily
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.OriginalLeafMovingCount
import Papers.WP.Proof.Spectral.CriticalMatching.FiniteCutPantsModel.CompleteCutModel
import Papers.WP.Proof.Spectral.WeilPetersson.SourceSpectralAdapters

/-! Residual exhaustion on exactly the same physically marked WP pants
leaves used in the counting and geometric events. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.CoreMarking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift WP.V5.Stage1.LeafNeighborhood
open WP.V5.PreassignedCut WP.V5.Stage1.PrimitiveTransport WP.V5.Stage1.CutNeighborhood
open WP.V5.ActualCutFibre WP.V5.CutCoreDictionary WP.V5.Stage1.NativePantsBoundaryPeriod
open WP.V5.Stage1.ReferenceCutModel WP.V5.Stage1.FiniteCutPantsModel
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.IntrinsicBoundary ConvexDomain
open WP.V5.Spectral WP.V5.Spectral.FunnelModes WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.CriticalMatching WP.V5.Task2.CriticalMoving.Wrappers
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}

/-- Whole source K.4 residual conclusion on the original marked good
tuple. Physical leaf identifications and all simultaneous signed model
markings are extracted from the actual native cut. -/
theorem source_original_pants_leaf_K4_cuspidal_zero
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {B : SourceBundle A AC.complete_domain} {W : ClassicalWPSource B}
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hCY : PositiveHyperbolicEigenfunctionHarnack) (hGraph : SourceGraphCertificates W)
    (a η b : ℝ) (ha : 0 < a) (hη : 0 < η) (hab : a+η < b) :
    ∃ j c₀ K : ℝ, 0 < j ∧ 0 < c₀ ∧ 0 < K ∧
      ∀ (c : ℝ), 0 < c → c < c₀ → b*c^2≤1/8 →
      ∀ (g n k : ℕ) (hs : WP.Stable g n) (o : T.Orbit g n k) (X : G.Moduli g n (fun _=>0))
        (κ : Fin k→H.Primitive g n X) (hκ : T.orbitMem o X κ)
        (leaf : Fin k→Fin (T.cut o).components), (∀ i,PantsLeafData (T.cut o) i (leaf i)) →
        let l := sourceLift W g n hs X
        let := sourceLift_discrete W g n hs X
        let := sourceLift_free W g n hs X
        let r := edgeResidualRadius g c
        let t := 1/4-a*c^2
        let X₀ := A.model g n X
        let F := cutClasses X₀.surface (AC.complete_domain g n X) X₀.curves l (physicalCut A X κ)
        (∀ i,a+η ≤ (1/4-modelEnergy (H.length (κ i)))/c^2 ∧
          (1/4-modelEnergy (H.length (κ i)))/c^2≤b) →
        (¬IsCompact (univ : Set (ActualPDE.Surface l.group))) →
        Module.finrank ℂ (actualWindowSpace l.group (hGraph g n hs X) t)=k →
        Real.sqrt k*(K*c^(-j)*Real.exp (-Real.sqrt (a+η)*c*r)/η) < 1 →
        (∀ (z : Fin k→ℍ), (∀ i,z i∈cutOpen l.group F) →
          (∀ i, sourceImage X₀ (AC.complete_domain g n X) l F (z i) =
            ((Cuts.cut o X κ hκ).piece (leaf i)).point '' intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model) →
          Function.Injective (jointNeighborhoodProjection l.group (fun _=>F) z (fun _=>r+2))) →
        Cusps.cuspidalLowMeasure ((literalCuspData W hGraph).atlas g n hs X)
          (hGraph g n hs X) {e | e.val≤t}=0 := by
  obtain ⟨j,c₀,K,hj,hc₀,hK,hFamily⟩ :=
    actual_native_K4_cuspidal_zero_on_good_family D M N FF hs03 hCY a η b ha hη hab
  refine ⟨j,c₀,K,hj,hc₀,hK,?_⟩
  intro c hc hSmall hcBand g n k hs o X κ hκ leaf hLeaf l _ _ r t X₀ F hDef hnc hDim hRate hInj
  let hX := AC.complete_domain g n X
  let hReg := B.regularity g n hs X
  let C := (W.typeData g n hs).sourceCusps X
  let _ : DiscreteTopology C.lift.group := C.discrete
  let _ : IsCancelSMul C.lift.group ℍ := C.free
  let Δ := l.group
  let _ : IsFiniteMeasure (ActualPDE.surfaceArea C.lift.group) := sourceLift_finiteArea W g n hs X
  let hF : OrbitSurface.area Δ univ≠⊤ := source_lift_finite_area X₀.surface hX l
  let cut := physicalCut A X κ
  let hsF := mappedFiniteCut_simple X₀.surface hX X₀.curves l cut (physicalCut_simple A T AC o X κ hκ)
  let hdF := mappedFiniteCut_disjoint X₀.surface hX X₀.curves l cut (physicalCut_disjoint A T AC o X κ hκ)
  let s (i : Fin k) : Waist := ⟨H.length (κ i),H.length_pos (κ i)⟩
  choose z hz hY he using
    fun i=>exists_original_component_native_completion A T AC Cuts o X κ hκ l (leaf i)
  have hDef' (i : Fin k) : a+η≤(1/4-actualFunnelEnergy FF (s i))/c^2 ∧
      (1/4-actualFunnelEnergy FF (s i))/c^2≤b := by
    rw [actual_funnel_spectral_bottom]
    exact hDef i
  refine hFamily c hc hSmall hcBand _ n C (hGraph g n hs X) hnc g k s (fun _=>F) z hz hDef'
    (hInj z hz hY) ?_ hDim hRate
  intro i
  dsimp only
  obtain ⟨v⟩ := he i
  obtain ⟨hp,_,_,hb,hArea⟩ := native_pants_whole_dictionary A T AC Cuts o X κ hκ l
    i (leaf i) (hLeaf i) (z i) (hz i) (hY i) v
  let C' := OriginalBD.borderedGeometry Δ F (z i) (hz i) hF hsF hdF
  let j : Fin C'.boundaries := ⟨0,by change C'.boundaries=1 at hb; omega⟩
  have hPeriod : C'.curves.length ((boundaryRealization Δ F (z i) (hz i) hF hsF hdF).curve j) =
      H.length (κ i) := native_leaf_waist_period A T AC Cuts o X κ hκ l leaf hLeaf i (z i) (hz i) v j
  let G' := cutSurface (sourceGroup X₀.surface hReg) l F (z i)
  let l' := cutLift (sourceGroup X₀.surface hReg) l F (z i)
  have hGrp : pieceGroup Δ F (z i)=l'.group := (cutLift_group (sourceGroup X₀.surface hReg) l F (z i)).symm
  obtain ⟨hGen,Q,bd,hBd⟩ := actual_native_pants_catalogues X₀ hX hReg l F hsF hdF (z i) (hz i) hp hb hArea
  have hBdLen : bd.lengths 0=H.length (κ i) := by
    have hj : Fin.cast hb j=0 := Subsingleton.elim _ _
    rw [←hj,hBd j]
    exact hPeriod
  have hWaist : (⟨bd.lengths 0,bd.lengths_pos 0⟩ : Waist)=s i := Subtype.ext hBdLen
  let ref := W.typeData 0 3 hs03
  have out := finite_cut_pants_complete_marking_for_lift G' l' Δ hF F hsF hdF (z i) (hz i)
    hGrp (native_core_eq X₀ hX hReg l F hsF hdF (z i) (hz i)) Q bd
    ref.reference ref.referencePeripheral ref.pants hGen (literalWaistLift ⟨bd.lengths 0,bd.lengths_pos 0⟩)
  let goal (S : Waist) : Prop :=
    let Γ := actualFunnelGroup S
    let := FF.discrete S
    let := FF.free S
    ∃ Φ : OrbitSurface Γ≃ₜ OrbitSurface (pieceGroup Δ F (z i)),
      Isometry Φ ∧ MeasurePreserving Φ (OrbitSurface.area Γ) (OrbitSurface.area (pieceGroup Δ F (z i))) ∧
      Φ '' imageDomain Γ (CoreCover.coreDomain (sourceParabolicAtWaist S.val S.property).val.group)=
        coreImage Δ F (z i) ∧
      ∃ (ED : Γ≃*pieceGroup Δ F (z i)) (A₀ : SL(2,ℝ)),
        (∀ γ : Γ,(ED γ:SL(2,ℝ))=A₀*γ*A₀⁻¹ ∨ (ED γ:SL(2,ℝ))= -(A₀*γ*A₀⁻¹)) ∧
        ∀ p : ℍ,Φ (OrbitSurface.projection Γ p)=OrbitSurface.projection (pieceGroup Δ F (z i)) (A₀ • p)
  change goal ⟨bd.lengths 0,bd.lengths_pos 0⟩ at out
  change goal (s i)
  exact hWaist ▸ out

end WP.V5.Stage1.LiteralCutTransplant
