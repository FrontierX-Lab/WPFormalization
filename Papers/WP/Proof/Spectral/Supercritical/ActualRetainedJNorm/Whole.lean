import Papers.WP.Proof.Spectral.Supercritical.ActualRetainedJNorm.Energy
import Papers.WP.Proof.Spectral.Supercritical.NativeRetainedStar.RootLeaves
import Papers.WP.Proof.Spectral.Supercritical.OriginalNativeBoundarySlots.Source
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
namespace WP.V5.Stage1.ActualRetainedJNorm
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
local instance retainedWholeDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance retainedWholeFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


/-- Source-facing actual J comparison on the genuine nested-event
complement. Both singleton and ROOT-parent identities and all SAME-caller
completions are supplied internally. Original geodesic gamma-gap supply and
surface min-max/counting remain separate obligations. -/
theorem source_actual_retained_J_mass_energy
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
    (u : OrbitSurface l.group→ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable l.group u)
    (hE : WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)<⊤)
    (hRayleigh : (WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)).toReal≤Lambda*‖hu.2.toLp u‖^2) :
    let tau:=R0/Real.sqrt (primitivePlanarEffectiveScale g n)
    let J:=ambientOrderedRetainedMeanMap A T AC o X κ l p hp b tau side root
    let m0:=WP.V5.Stage1.NativeRetainedStar.nativeRetainedRootMass A T AC o X κ l p side b tau
    let m:=WP.V5.Stage1.NativeRetainedStar.nativeRetainedLeafMass A T AC o X κ l p side b tau
    let kap:=WP.V5.Stage1.NativeRetainedStar.nativeRetainedConductance A T AC o X κ l p side b tau
    (Real.sqrt ((1-52*Lambda/gamma)/(1+4*b))-
      Real.sqrt ((2*K/tau+4*K*(20*Real.pi*K/(b*gamma)))*Lambda))^2*‖hu.2.toLp u‖^2≤
        WP.V5.Spectral.SupercriticalStar.starMass m0 m (fun v=>(J (hu.2.toLp u) v).re)+
          WP.V5.Spectral.SupercriticalStar.starMass m0 m (fun v=>(J (hu.2.toLp u) v).im) ∧
    WP.V5.Spectral.SupercriticalStar.starEnergy kap (fun v=>(J (hu.2.toLp u) v).re)+
      WP.V5.Spectral.SupercriticalStar.starEnergy kap (fun v=>(J (hu.2.toLp u) v).im)≤
      (1+Real.sqrt (2*tau*(20*Real.pi*K/(b*gamma))))^2*
        (WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)).toReal := by
  obtain ⟨e⟩:=same_caller_native_completions A T AC Cuts o X κ hκ l p hp hY
  have hleaves:=WP.V5.Stage1.NativeRetainedStar.actual_native_retained_edge_root_leaf A T AC Cuts C o X κ hκ l hg
    p hp hY root hrootpos side hside hgen b R0 delta hdelta hcollar hQ hlen hX
  have htau : 0<R0/Real.sqrt (primitivePlanarEffectiveScale g n):=div_pos hR0 (Real.sqrt_pos.mpr hQ)
  refine ⟨?_,?_⟩
  · exact actual_original_retained_J_mass_lower A T AC Cuts o X κ hκ l p hp hY e side hside hgen
      root hrootpos K _ hK htau hcusp b delta hb0 hsmall hdelta hlen
      (fun i hi=>(hleaves.1 i hi).1) hG gamma hgamma hgamma1 hgap Lambda hLambda hsmallLambda
      hbracket u hu hE hRayleigh
  · exact actual_original_retained_J_energy A T AC Cuts o X κ hκ l p hp hY e side hside hgen root
      K _ hK htau hcusp b delta hb0 hsmall hdelta hlen (fun i hi=>(hleaves.1 i hi).2.1)
      hG gamma hgamma hgamma1 hgap u hu hE

end WP.V5.Stage1.ActualRetainedJNorm
