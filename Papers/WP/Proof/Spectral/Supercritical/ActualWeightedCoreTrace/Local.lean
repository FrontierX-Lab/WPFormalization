import Papers.WP.Proof.Spectral.Supercritical.OriginalNativeSidePairs.Radii
import Papers.WP.Proof.Spectral.Supercritical.ActualNativeCoreTrace.Trace

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.Stage1.ActualWeightedCoreTrace
open WP.V5.Stage1.OriginalNativeSidePairs WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Stage1.ActualCoreMean
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.ActualNativeCoreTrace WP.V5.Stage1.OriginalNativeMassPartition WP.V5.Stage1.OriginalNativeBoundarySlots MeasureTheory Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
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
local instance weightedCoreTraceDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance weightedCoreTraceFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


/-- The original smooth function observed at its ACTUAL original formal
slot's signed physical endpoint, in its SAME ambient primitive chart. -/
def originalEndpointObservation (p : Fin (T.cut o).components→ℍ)
    (hp : ∀c,p c∈cutOpen l.group F)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (b : ℝ) (u : OrbitSurface l.group→ℂ) (s : Fin k×Fin 2) : ℂ :=
  ∫theta,u (OrbitSurface.projection l.group
    ((actualPrimitiveFermiChart l.group (primitiveEquiv (B).surface hc (B).curves l
      (A.primitiveEquiv g n X (κ s.1)))).symm
        (originalCatalogRadius A T AC Cuts o X κ hκ l p hp e b s,theta))) ∂circleMeasure

/-- The 5083 actual chosen inward radii equal the genuine original catalog
radii. Thus the trace error is supplied for the ACTUAL signed endpoints,
without any observation/phase/result matching premise. -/
theorem actual_original_catalog_core_trace
    (p : Fin (T.cut o).components→ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (c : Fin (T.cut o).components) (b : ℝ) (hb : ∀i,H.length (κ i)<b)
    (hsmall : b≤(2*Real.exp 1)⁻¹)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (gamma : ℝ) (hgamma : 0<gamma)
    (hgap : originalNeumannVarianceGap (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c))
      (pieceDomain_interior_nonempty l.group F (p c) (hp c)) gamma)
    (u : OrbitSurface l.group→ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable l.group u)
    (hE : WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)<⊤) :
    ENNReal.ofReal b*(∑s : {s : Fin k×Fin 2 // (T.cut o).edgeVertex s=c},
      ENNReal.ofReal (‖originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u s.val-
        ambientCoreMeanMap A T AC o X κ l p hp b (hu.2.toLp u) c‖^2))≤
      ENNReal.ofReal (2*(4/gamma+1))*domainGradientEnergy (pieceGroup l.group F (p c))
        (actualTrimmedPieceDomain l.group F (p c) b)
        (fun t=>fderiv ℝ (planeLift l.group u) t (1,0))
        (fun t=>fderiv ℝ (planeLift l.group u) t (0,1)) := by
  obtain ⟨lo,hi,r,hspec,_,htrace⟩:=actual_original_incident_core_trace A T AC Cuts o X κ hκ l
    p hp c (e c) b hb hsmall hG gamma hgamma hgap u hu hE
  dsimp only at hspec htrace
  let eqv:=nativeBoundaryEquiv A T AC Cuts o X κ hκ l c (p c) (hp c) (e c)
  have hr (v) : r v=actualNativeCatalogRadius l.group F HS HD (p c) (hp c) b v := by
    apply actual_native_inward_radius_eq_catalog l.group F HS HD (p c) (hp c) v
      (lo v) (hi v) _ (r v) _ (hspec v).1
    · exact (hspec v).2.trans (interior_mono (actualTrimmedPieceDomain_subset l.group F (p c) b))
    · apply physicalTrimmingRadius_pos _ b (finiteCutBoundaryPeriod_pos l.group F HS HD (p c) (hp c) v)
      rw [nativeBoundaryEquiv_period A T AC Cuts o X κ hκ l c (p c) (hp c) (e c)]
      exact hb _
  have hcat (s : {s : Fin k×Fin 2 // (T.cut o).edgeVertex s=c}) :
      originalCatalogRadius A T AC Cuts o X κ hκ l p hp e b s.val=
        actualNativeCatalogRadius l.group F HS HD (p c) (hp c) b (eqv.symm s) := by
    rcases s with ⟨s,hs⟩
    cases hs
    rfl
  convert htrace using 1
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  dsimp only [originalEndpointObservation]
  rw [hcat s,←hr (eqv.symm s)]

end WP.V5.Stage1.ActualWeightedCoreTrace
