import Papers.WP.Proof.Spectral.Supercritical.OriginalCollarEnergy.Original
import Papers.WP.Proof.Spectral.Supercritical.ActualWeightedCoreTrace.Weighted
import Papers.WP.Proof.Spectral.Supercritical.ComplexCutContraction.Native

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.Stage1.OriginalCollarEnergy
open WP.V5.Stage1.ActualWeightedCoreTrace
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
local instance actualContractionDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance actualContractionFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


/-- The actual signed physical collar and actual weighted trace estimates
supply BOTH formerly partial analytic inputs to the original full physical
complex contraction. No energy/error inequality remains a premise. -/
theorem actual_original_contracted_mean_energy
    (p : Fin (T.cut o).components→ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (side : Fin k→Finset (Fin (T.cut o).components))
    (hside : ∀i,(T.cut o).IsSide i (side i)) (hgen : ∀i,(T.cut o).SideGenus (side i) 0)
    (root : Fin (T.cut o).components) (hrootpos : 0<(T.cut o).genus root)
    (K tau : ℝ) (hK : 0≤K) (htau : 0<tau)
    (hcusp : ∀i,(((T.cut o).cuspSet (side i)).card:ℝ)≤K)
    (b delta : ℝ) (hb0 : 0<b) (hsmall : b≤(2*Real.exp 1)⁻¹)
    (hdelta : delta≤b/4) (hlen : ∀i,H.length (κ i)≤delta)
    (hiso : ∀i∈WP.V5.Stage1.RetainedCapBudget.retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b tau,
      side i={WP.RandomGeometry.PlanarCut.childEnd (T.cut o) side i})
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (gamma : ℝ) (hgamma : 0<gamma) (hgamma1 : gamma≤1)
    (hgap : ∀c,originalNeumannVarianceGap (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c))
      (pieceDomain_interior_nonempty l.group F (p c) (hp c)) gamma)
    (u : OrbitSurface l.group→ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable l.group u)
    (hE : WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)<⊤) :
    let retained:=WP.V5.Stage1.RetainedCapBudget.retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b tau
    let contracted:=Finset.univ \ retained.image (WP.RandomGeometry.PlanarCut.childEnd (T.cut o) side)
    (∑v∈contracted,(ConvexDomain.canonicalArea (pieceGroup l.group F (p v)) (pieceDomain l.group F (p v))
      ((closedPieceAmbientMap l.group F (p v)) ⁻¹' actualTrimmedAmbient l.group F b)).toReal*
      ‖ambientCoreMeanMap A T AC o X κ l p hp b (hu.2.toLp u) v-
        ambientCoreMeanMap A T AC o X κ l p hp b (hu.2.toLp u) root‖^2)≤
      (2*K/tau+4*K*(20*Real.pi*K/(b*gamma)))*
        (WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)).toReal := by
  have hb : ∀i,H.length (κ i)<b := by
    intro i
    have hl:=hlen i
    linarith
  exact ComplexCutContraction.original_native_cut_contracted_mean_energy_complex A T AC o X κ hκ l
    (Cuts.cut o X κ hκ) p hp hY side hside hgen root hrootpos b K tau
    (20*Real.pi*K/(b*gamma))
    (WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)).toReal
    hK htau hcusp delta hdelta hlen
    (ambientCoreMeanMap A T AC o X κ l p hp b (hu.2.toLp u))
    (fun i=>originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u (i,0))
    (fun i=>originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b u (i,1))
    hiso (original_physical_collar_energy_real A T AC Cuts o X κ hκ l p hp hY e b hb hsmall hG u hu hE)
    (actual_original_weighted_endpoint_trace A T AC Cuts o X κ hκ l p hp hY e side hside hgen
      K hK hcusp b hb0 hb hsmall hG gamma hgamma hgamma1 hgap u hu hE)

end WP.V5.Stage1.OriginalCollarEnergy
