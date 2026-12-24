import Papers.WP.Proof.Spectral.Supercritical.ActualWeightedCoreTrace.Global
import Papers.WP.Proof.Spectral.Supercritical.RetainedCapBudget.Mass
import Papers.WP.Proof.Spectral.Supercritical.OriginalNativeBoundarySlots.Source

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
local instance sourceWeightedTraceDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance sourceWeightedTraceFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


/-- Actual source branch masses weight the true physical endpoint errors.
The global constant is derived from original cusp budgets and the actual
Neumann trace proof; it is not an error or desired-bound field. -/
theorem actual_original_weighted_endpoint_trace
    (p : Fin (T.cut o).components→ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (side : Fin k→Finset (Fin (T.cut o).components))
    (hside : ∀i,(T.cut o).IsSide i (side i)) (hgen : ∀i,(T.cut o).SideGenus (side i) 0)
    (K : ℝ) (hK : 0≤K) (hcusp : ∀i,(((T.cut o).cuspSet (side i)).card:ℝ)≤K)
    (b : ℝ) (hb0 : 0<b) (hb : ∀i,H.length (κ i)<b) (hsmall : b≤(2*Real.exp 1)⁻¹)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (gamma : ℝ) (hgamma : 0<gamma) (hgamma1 : gamma≤1)
    (hgap : ∀c,originalNeumannVarianceGap (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c))
      (pieceDomain_interior_nonempty l.group F (p c) (hp c)) gamma)
    (u : OrbitSurface l.group→ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable l.group u)
    (hE : WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)<⊤) :
    (∑i : Fin k,RetainedCapBudget.nativeSideMass A T AC o X κ l p (side i)
      (actualTrimmedAmbient l.group F b)*
      (‖originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u (i,0)-
          ambientCoreMeanMap A T AC o X κ l p hp b (hu.2.toLp u) ((T.cut o).edgeVertex (i,0))‖^2+
       ‖originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u (i,1)-
          ambientCoreMeanMap A T AC o X κ l p hp b (hu.2.toLp u) ((T.cut o).edgeVertex (i,1))‖^2))≤
      (20*Real.pi*K/(b*gamma))*(WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)).toReal := by
  let err:=fun s : Fin k×Fin 2=>
    ‖originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u s-
      ambientCoreMeanMap A T AC o X κ l p hp b (hu.2.toLp u) ((T.cut o).edgeVertex s)‖^2
  let W:=fun i=>RetainedCapBudget.nativeSideMass A T AC o X κ l p (side i)
    (actualTrimmedAmbient l.group F b)
  let E0:=(WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)).toReal
  have hmass (i : Fin k) : W i≤2*Real.pi*K := by
    exact (RetainedCapBudget.nativeSideMass_le A T AC Cuts o X κ hκ l p hp hY i (side i)
      (hside i) (hgen i) _).trans (mul_le_mul_of_nonneg_left (by linarith [hcusp i]) (by positivity))
  have hweighted : (∑i : Fin k,W i*(err (i,0)+err (i,1)))≤
      (2*Real.pi*K)*(∑s : Fin k×Fin 2,err s) := by
    calc
      _=∑s : Fin k×Fin 2,W s.1*err s := by
        simp only [Fintype.sum_prod_type,Fin.sum_univ_two,mul_add]
      _≤∑s : Fin k×Fin 2,(2*Real.pi*K)*err s :=
        Finset.sum_le_sum (fun s _=>mul_le_mul_of_nonneg_right (hmass s.1) (sq_nonneg _))
      _=_ := (Finset.mul_sum _ _ _).symm
  have ht:=global_original_endpoint_trace_real A T AC Cuts o X κ hκ l p hp hY e b hb0.le hb hsmall
    hG gamma hgamma hgap u hu hE
  change b*(∑s : Fin k×Fin 2,err s)≤(2*(4/gamma+1))*E0 at ht
  have hC : 2*(4/gamma+1)≤10/gamma := by
    apply (le_div_iff₀ hgamma).mpr
    field_simp
    linarith
  have hfin : b*(∑i : Fin k,W i*(err (i,0)+err (i,1)))≤(20*Real.pi*K/gamma)*E0 := by
    calc
      _≤b*((2*Real.pi*K)*(∑s : Fin k×Fin 2,err s)) := mul_le_mul_of_nonneg_left hweighted hb0.le
      _=(2*Real.pi*K)*(b*(∑s : Fin k×Fin 2,err s)) := by ring
      _≤(2*Real.pi*K)*((2*(4/gamma+1))*E0) := mul_le_mul_of_nonneg_left ht (by positivity)
      _≤(2*Real.pi*K)*((10/gamma)*E0) := by gcongr
      _=(20*Real.pi*K/gamma)*E0 := by ring
  change (∑i : Fin k,W i*(err (i,0)+err (i,1)))≤(20*Real.pi*K/(b*gamma))*E0
  have hrw : ((20*Real.pi*K/gamma)*E0)/b=(20*Real.pi*K/(b*gamma))*E0 := by ring
  rw [←hrw]
  exact (le_div_iff₀ hb0).mpr (by simpa only [mul_comm] using hfin)

end WP.V5.Stage1.ActualWeightedCoreTrace
