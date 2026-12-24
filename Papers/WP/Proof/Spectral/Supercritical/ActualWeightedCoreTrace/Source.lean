import Papers.WP.Proof.Spectral.Supercritical.ActualWeightedCoreTrace.Weighted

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
local instance sourceUniformWeightedTraceDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance sourceUniformWeightedTraceFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


/-- The SAME original completion/physical endpoint family is produced
BEFORE ALL side budgets, widths, original caller gaps and ambient functions.
The random-cut positive gap remains a separate paper-OWN supplier. -/
theorem source_original_weighted_endpoint_trace
    (p : Fin (T.cut o).components→ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    : ∃e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c),∀
    (side : Fin k→Finset (Fin (T.cut o).components))
    (_hside : ∀i,(T.cut o).IsSide i (side i)) (_hgen : ∀i,(T.cut o).SideGenus (side i) 0)
    (K : ℝ) (_hK : 0≤K) (_hcusp : ∀i,(((T.cut o).cuspSet (side i)).card:ℝ)≤K)
    (b : ℝ) (_hb0 : 0<b) (_hb : ∀i,H.length (κ i)<b) (_hsmall : b≤(2*Real.exp 1)⁻¹)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (gamma : ℝ) (_hgamma : 0<gamma) (_hgamma1 : gamma≤1)
    (_hgap : ∀c,originalNeumannVarianceGap (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c))
      (pieceDomain_interior_nonempty l.group F (p c) (hp c)) gamma)
    (u : OrbitSurface l.group→ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable l.group u)
    (_hE : WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)<⊤),
    (∑i : Fin k,RetainedCapBudget.nativeSideMass A T AC o X κ l p (side i)
      (actualTrimmedAmbient l.group F b)*
      (‖originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u (i,0)-
          ambientCoreMeanMap A T AC o X κ l p hp b (hu.2.toLp u) ((T.cut o).edgeVertex (i,0))‖^2+
       ‖originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u (i,1)-
          ambientCoreMeanMap A T AC o X κ l p hp b (hu.2.toLp u) ((T.cut o).edgeVertex (i,1))‖^2))≤
      (20*Real.pi*K/(b*gamma))*(WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)).toReal := by
  obtain ⟨e⟩:=same_caller_native_completions A T AC Cuts o X κ hκ l p hp hY
  refine ⟨e,?_⟩
  intro side hside hgen K hK hcusp b hb0 hb hsmall hG gamma hgamma hgamma1 hgap u hu hE
  exact actual_original_weighted_endpoint_trace A T AC Cuts o X κ hκ l p hp hY e side hside hgen
    K hK hcusp b hb0 hb hsmall hG gamma hgamma hgamma1 hgap u hu hE

end WP.V5.Stage1.ActualWeightedCoreTrace
