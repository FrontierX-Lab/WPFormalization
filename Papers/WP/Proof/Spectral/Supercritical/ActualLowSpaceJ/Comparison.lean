import Papers.WP.Proof.Spectral.Supercritical.ActualLowSpaceJ.RawMap
import Papers.WP.Proof.Spectral.Supercritical.OriginalCollarEnergy.Contraction
import Papers.WP.Proof.Spectral.Supercritical.ActualTreeMass.Source
import Papers.WP.Proof.Spectral.Supercritical.ActualRetainedMeanMass.Native

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.Stage1.ActualLowSpaceJ
open WP.V5.Stage1.ActualRetainedJNorm
open WP.V5.Spectral.RawLowSpace
open WP.RandomGeometry WP.Critical WP.V5.DenseGeometry
open WP.V5.Stage1.OriginalCollarEnergy WP.V5.Stage1.ActualRetainedMeanMass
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
local instance rawComparisonDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance rawComparisonFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


variable [IsFiniteMeasure (ActualPDE.surfaceArea l.group)]

/-- Both actual comparison bounds on the FULL genuine raw positive-prefix
space plus literal constant. Smoothness/finite energy/Rayleigh are internally
produced for EVERY vector; no low-space result or count law is a premise. -/
theorem source_raw_complete_J_mass_energy
    (C : CollarGeometry G H T) (hg : 17≤g)
    (p : Fin (T.cut o).components→ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (side : Fin k→Finset (Fin (T.cut o).components))
    (hside : ∀i,(T.cut o).IsSide i (side i)) (hgen : ∀i,(T.cut o).SideGenus (side i) 0)
    (root : Fin (T.cut o).components) (hrootpos : 0<(T.cut o).genus root)
    (K : ℝ) (hK : 0≤K) (hcusp : ∀i,(((T.cut o).cuspSet (side i)).card:ℝ)≤K)
    (b R0 delta : ℝ) (hb0 : 0<b) (hsmall : b≤(2*Real.exp 1)⁻¹)
    (hdelta : delta≤b/4) (hcollar : delta<2*Real.arsinh 1)
    (hR0 : 0<R0) (hQ : 0<primitivePlanarEffectiveScale g n)
    (hlen : ∀i,H.length (κ i)≤delta)
    (hX : X∉WP.V5.Stage1.NestedPlanarOrbits.nestedPathEvent T (physicalP*R0) delta)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (gamma : ℝ) (hgamma : 0<gamma) (hgamma1 : gamma≤1)
    (hgap : ∀c,originalNeumannVarianceGap (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c))
      (pieceDomain_interior_nonempty l.group F (p c) (hp c)) gamma)
    (Lambda : ℝ) (hLambda : 0≤Lambda) (hsmallLambda : 52*Lambda≤gamma)
    (hbracket : 0≤Real.sqrt ((1-52*Lambda/gamma)/(1+4*b))-
      Real.sqrt ((2*K/(R0/Real.sqrt (primitivePlanarEffectiveScale g n))+
        4*K*(20*Real.pi*K/(b*gamma)))*Lambda))
    (f : rawWindow l.group hG Lambda) :
    let tau:=R0/Real.sqrt (primitivePlanarEffectiveScale g n)
    let J:=rawRetainedJMap A T AC o X κ l p hp b tau side root hG Lambda
    let m0:=WP.V5.Stage1.NativeRetainedStar.nativeRetainedRootMass A T AC o X κ l p side b tau
    let m:=WP.V5.Stage1.NativeRetainedStar.nativeRetainedLeafMass A T AC o X κ l p side b tau
    let kap:=WP.V5.Stage1.NativeRetainedStar.nativeRetainedConductance A T AC o X κ l p side b tau
    (Real.sqrt ((1-52*Lambda/gamma)/(1+4*b))-
      Real.sqrt ((2*K/tau+4*K*(20*Real.pi*K/(b*gamma)))*Lambda))^2*‖(rawToWindow l.group hG Lambda f : ActualPDE.L2Space l.group)‖^2≤
        WP.V5.Spectral.SupercriticalStar.starMass m0 m (fun v=>(J f v).re)+
          WP.V5.Spectral.SupercriticalStar.starMass m0 m (fun v=>(J f v).im) ∧
    WP.V5.Spectral.SupercriticalStar.starEnergy kap (fun v=>(J f v).re)+
      WP.V5.Spectral.SupercriticalStar.starEnergy kap (fun v=>(J f v).im)≤
      (1+Real.sqrt (2*tau*(20*Real.pi*K/(b*gamma))))^2*
        (WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (rawToWindow l.group hG Lambda f : ActualPDE.L2Space l.group)).toReal := by
  have he:=raw_complete_energy_bound (A:=A) (X:=X) (l:=l) (hG:=hG) (t:=Lambda) (ht:=hLambda) (f:=f)
  exact source_actual_retained_J_mass_energy A T AC Cuts o X κ hκ l C hg p hp hY side hside hgen
    root hrootpos K hK hcusp b R0 delta hb0 hsmall hdelta hcollar hR0 hQ hlen hX
    hG gamma hgamma hgamma1 hgap Lambda hLambda hsmallLambda hbracket
    f.val (rawWindow_smooth l.group hG Lambda f) he.1 he.2

end WP.V5.Stage1.ActualLowSpaceJ
