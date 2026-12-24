import Papers.WP.Proof.Spectral.Supercritical.ActualWeightedCoreTrace.Local
import Papers.WP.Proof.Spectral.Supercritical.TrimmedGradientPartition.Source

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
local instance weightedGlobalTraceDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance weightedGlobalTraceFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


/-- Sum the actual component traces BEFORE using the global energy budget.
No number-of-boundaries or number-of-components factor is introduced. -/
theorem global_original_endpoint_trace_nn
    (p : Fin (T.cut o).components→ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (b : ℝ) (hb : ∀i,H.length (κ i)<b) (hsmall : b≤(2*Real.exp 1)⁻¹)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (gamma : ℝ) (hgamma : 0<gamma)
    (hgap : ∀c,originalNeumannVarianceGap (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c))
      (pieceDomain_interior_nonempty l.group F (p c) (hp c)) gamma)
    (u : OrbitSurface l.group→ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable l.group u)
    (hE : WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)<⊤) :
    ENNReal.ofReal b*(∑s : Fin k×Fin 2,
      ENNReal.ofReal (‖originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u s-
        ambientCoreMeanMap A T AC o X κ l p hp b (hu.2.toLp u) ((T.cut o).edgeVertex s)‖^2))≤
      ENNReal.ofReal (2*(4/gamma+1))*WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u) := by
  let f:=fun s : Fin k×Fin 2=>ENNReal.ofReal
    (‖originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u s-
      ambientCoreMeanMap A T AC o X κ l p hp b (hu.2.toLp u) ((T.cut o).edgeVertex s)‖^2)
  have hsum : (∑s : Fin k×Fin 2,f s)=
      ∑c : Fin (T.cut o).components,∑s : {s : Fin k×Fin 2 // (T.cut o).edgeVertex s=c},
        ENNReal.ofReal (‖originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u s.val-
          ambientCoreMeanMap A T AC o X κ l p hp b (hu.2.toLp u) c‖^2) := by
    calc
      _=∑s : (Σc : Fin (T.cut o).components,{s : Fin k×Fin 2 // (T.cut o).edgeVertex s=c}),f s.2.val :=
        ((Equiv.sigmaFiberEquiv (T.cut o).edgeVertex).sum_comp f).symm
      _=∑c : Fin (T.cut o).components,∑s : {s : Fin k×Fin 2 // (T.cut o).edgeVertex s=c},f s.val :=
        Fintype.sum_sigma _
      _=_ := by
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro s _
        simp only [f,s.property]
  change ENNReal.ofReal b*(∑s : Fin k×Fin 2,f s)≤_
  rw [hsum,Finset.mul_sum]
  calc
    _≤∑c : Fin (T.cut o).components,ENNReal.ofReal (2*(4/gamma+1))*
        domainGradientEnergy (pieceGroup l.group F (p c)) (actualTrimmedPieceDomain l.group F (p c) b)
          (fun t=>fderiv ℝ (planeLift l.group u) t (1,0))
          (fun t=>fderiv ℝ (planeLift l.group u) t (0,1)) :=
      Finset.sum_le_sum (fun c _=>actual_original_catalog_core_trace A T AC Cuts o X κ hκ l
        p hp e c b hb hsmall hG gamma hgamma (hgap c) u hu hE)
    _≤_ := by
      rw [←Finset.mul_sum]
      apply mul_le_mul_right
      apply TrimmedGradientPartition.original_sum_trimmed_gradient_energy_le_closed A T AC o X κ hκ l
        (Cuts.cut o X κ hκ) p hp hY b _ hG u hu
      intro a ha
      obtain ⟨d,hd,rfl⟩:=Finset.mem_map.mp ha
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hd
      change Classes.length l.group (primitiveEquiv (B).surface hc (B).curves l
        (A.primitiveEquiv g n X (κ i)))<b
      rw [primitiveEquiv_length,A.length_eq]
      exact hb i

/-- Real form of the genuine complete actual endpoint estimate. -/
theorem global_original_endpoint_trace_real
    (p : Fin (T.cut o).components→ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (b : ℝ) (hb0 : 0≤b) (hb : ∀i,H.length (κ i)<b) (hsmall : b≤(2*Real.exp 1)⁻¹)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (gamma : ℝ) (hgamma : 0<gamma)
    (hgap : ∀c,originalNeumannVarianceGap (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c))
      (pieceDomain_interior_nonempty l.group F (p c) (hp c)) gamma)
    (u : OrbitSurface l.group→ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable l.group u)
    (hE : WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)<⊤) :
    b*(∑s : Fin k×Fin 2,
      ‖originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u s-
        ambientCoreMeanMap A T AC o X κ l p hp b (hu.2.toLp u) ((T.cut o).edgeVertex s)‖^2)≤
      (2*(4/gamma+1))*(WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)).toReal := by
  have hnn:=global_original_endpoint_trace_nn A T AC Cuts o X κ hκ l p hp hY e b hb hsmall
    hG gamma hgamma hgap u hu hE
  have hfin : ENNReal.ofReal (2*(4/gamma+1))*
      WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)≠⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE.ne
  have hreal:=ENNReal.toReal_mono hfin hnn
  rw [ENNReal.toReal_mul,ENNReal.toReal_sum (fun _ _=>ENNReal.ofReal_ne_top)] at hreal
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hb0,
    ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (by positivity : 0≤2*(4/gamma+1))]
    using hreal

end WP.V5.Stage1.ActualWeightedCoreTrace
