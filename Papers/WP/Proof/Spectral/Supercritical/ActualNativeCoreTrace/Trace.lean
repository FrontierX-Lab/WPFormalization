import Papers.WP.Proof.Spectral.Supercritical.ActualNativeCoreTrace.Mean
import Papers.WP.Proof.Spectral.Supercritical.ActualNativeCoreTrace.Label
import Papers.WP.Proof.Spectral.Supercritical.OriginalNativeBoundarySlots.Sums
import Papers.WP.Proof.Geometry.ActualNativeCoreTrace.ActualNativeCoreMeanTrace

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.Stage1.ActualNativeCoreTrace
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Stage1.ActualCoreMean WP.V5.Stage1.OriginalNativeBoundarySlots MeasureTheory Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _=>0))
  (κ : Fin k→H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance nativeOriginalTraceDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance nativeOriginalTraceFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


/-- Actual ambient smooth/H1 data supply the physical original-slot
core-trace estimate. The mean and primitive class are BOTH genuinely
identified; no endpoint-trace/error supplier is assumed. -/
theorem actual_original_incident_core_trace
    (p : Fin (T.cut o).components → ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (c : Fin (T.cut o).components)
    (e : SameImageCompletionData (Q (p c) (hp c)) (R c))
    (b : ℝ) (hb : ∀i,H.length (κ i)<b) (hsmall : b≤(2*Real.exp 1)⁻¹)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (gamma : ℝ) (hgamma : 0<gamma)
    (hgap : originalNeumannVarianceGap (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c))
      (pieceDomain_interior_nonempty l.group F (p c) (hp c)) gamma)
    (u : OrbitSurface l.group → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable l.group u)
    (hE : WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)<⊤) :
    let NB:=ConnectedComponents (ConvexDomain.boundary (pieceGroup l.group F (p c))
      (pieceDomain l.group F (p c)))
    let eqv:=nativeBoundaryEquiv A T AC Cuts o X κ hκ l c (p c) (hp c) e
    let label:=fun s : {s : Fin k × Fin 2 // (T.cut o).edgeVertex s=c}=>
      primitiveEquiv (B).surface hc (B).curves l (A.primitiveEquiv g n X (κ s.val.1))
    let gx:=fun t=>fderiv ℝ (planeLift l.group u) t (1,0)
    let gy:=fun t=>fderiv ℝ (planeLift l.group u) t (0,1)
    ∃ lo hi r : NB → ℝ,
      (∀v,(((lo v=physicalTrimmingRadius (finiteCutBoundaryPeriod l.group F HS HD (p c) (hp c) v) b ∧
          hi v=physicalTrimmingRadius (finiteCutBoundaryPeriod l.group F HS HD (p c) (hp c) v) b+1 ∧
          r v=physicalTrimmingRadius (finiteCutBoundaryPeriod l.group F HS HD (p c) (hp c) v) b) ∨
        (lo v= -(physicalTrimmingRadius (finiteCutBoundaryPeriod l.group F HS HD (p c) (hp c) v) b+1) ∧
          hi v= -physicalTrimmingRadius (finiteCutBoundaryPeriod l.group F HS HD (p c) (hp c) v) b ∧
          r v= -physicalTrimmingRadius (finiteCutBoundaryPeriod l.group F HS HD (p c) (hp c) v) b)) ∧
        ((actualCutLiftFermiChart l.group
          (boundaryComponentLift l.group F HS HD (p c) (hp c) v).val.1.val
          (boundaryComponentLift l.group F HS HD (p c) (hp c) v).val.2).symm ''
            (Ioo (lo v) (hi v) ×ˢ (univ : Set ℝ)) ⊆
              interior (actualTrimmedPieceDomain l.group F (p c) b)))) ∧
      (∀v,r v=physicalTrimmingRadius (H.length (κ (eqv v).val.1)) b ∨
        r v= -physicalTrimmingRadius (H.length (κ (eqv v).val.1)) b) ∧
      ENNReal.ofReal b *
        (∑s : {s : Fin k × Fin 2 // (T.cut o).edgeVertex s=c},
          ENNReal.ofReal (‖(∫ theta,u (OrbitSurface.projection l.group
            ((actualPrimitiveFermiChart l.group (label s)).symm (r (eqv.symm s),theta))) ∂circleMeasure)-
              ambientCoreMeanMap A T AC o X κ l p hp b (hu.2.toLp u) c‖^2))≤
        ENNReal.ofReal (2*(4/gamma+1))*domainGradientEnergy (pieceGroup l.group F (p c))
          (actualTrimmedPieceDomain l.group F (p c) b) gx gy := by
  dsimp only
  have hF : ∀a∈F,Classes.length l.group a<b := by
    intro a ha
    obtain ⟨d,hd,rfl⟩:=Finset.mem_map.mp ha
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hd
    change Classes.length l.group (primitiveEquiv (B).surface hc (B).curves l
      (A.primitiveEquiv g n X (κ i)))<b
    rw [primitiveEquiv_length,A.length_eq]
    exact hb i
  obtain ⟨lo,hi,r,hspec,htrace⟩:=actual_native_core_mean_trace_bound l.group
    (source_lift_finite_area (B).surface hc l) F HS HD (p c) (hp c) b hF hsmall
    hG gamma hgamma hgap u hu hE
  let NB:=ConnectedComponents (ConvexDomain.boundary (pieceGroup l.group F (p c))
    (pieceDomain l.group F (p c)))
  let eqv:=nativeBoundaryEquiv A T AC Cuts o X κ hκ l c (p c) (hp c) e
  let mean:=ambientCoreMeanMap A T AC o X κ l p hp b (hu.2.toLp u) c
  let f:=fun v : NB=>ENNReal.ofReal (‖(∫ theta,u (OrbitSurface.projection l.group
    ((actualPrimitiveFermiChart l.group
      (boundaryComponentLift l.group F HS HD (p c) (hp c) v).val.1.val).symm (r v,theta))) ∂circleMeasure)-mean‖^2)
  have hmean:=ambient_core_mean_eq_trimmed_average A T AC o X κ l p hp b c u hu.2
  change mean=(⨍ y,(u ∘ closedPieceAmbientMap l.group F (p c) ∘
    actualTrimmedPieceInclusion l.group F (p c) b) y
      ∂ConvexDomain.canonicalArea (pieceGroup l.group F (p c))
        (actualTrimmedPieceDomain l.group F (p c) b)) at hmean
  rw [←hmean] at htrace
  refine ⟨lo,hi,r,hspec,?_,?_⟩
  · intro v
    have hper:=nativeBoundaryEquiv_period A T AC Cuts o X κ hκ l c (p c) (hp c) e v
    rcases (hspec v).1 with ⟨_,_,hr⟩|⟨_,_,hr⟩
    · left
      exact hr.trans (congrArg (fun t=>physicalTrimmingRadius t b) hper)
    · right
      exact hr.trans (congrArg (fun t=> -physicalTrimmingRadius t b) hper)
  · have hlabel (s : {s : Fin k × Fin 2 // (T.cut o).edgeVertex s=c}) :
        (boundaryComponentLift l.group F HS HD (p c) (hp c) (eqv.symm s)).val.1.val=
          primitiveEquiv (B).surface hc (B).curves l (A.primitiveEquiv g n X (κ s.val.1)) := by
      simpa only [eqv,Equiv.apply_symm_apply] using
        native_boundary_original_ambient_label A T AC Cuts o X κ hκ l c (p c) (hp c) e (eqv.symm s)
    have hsum :
        (∑s : {s : Fin k × Fin 2 // (T.cut o).edgeVertex s=c},ENNReal.ofReal
          (‖(∫ theta,u (OrbitSurface.projection l.group
            ((actualPrimitiveFermiChart l.group (primitiveEquiv (B).surface hc (B).curves l
              (A.primitiveEquiv g n X (κ s.val.1)))).symm (r (eqv.symm s),theta))) ∂circleMeasure)-mean‖^2))=
          ∑'v : NB,f v := by
      calc
        _=∑s : {s : Fin k × Fin 2 // (T.cut o).edgeVertex s=c},f (eqv.symm s) := by
          apply Finset.sum_congr rfl
          intro s _
          dsimp only [f]
          rw [hlabel s]
        _=∑'s : {s : Fin k × Fin 2 // (T.cut o).edgeVertex s=c},f (eqv.symm s) := (tsum_fintype _).symm
        _=_ :=eqv.symm.tsum_eq f
    rw [hsum]
    exact htrace

end WP.V5.Stage1.ActualNativeCoreTrace
