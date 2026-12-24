import Papers.WP.Proof.Spectral.Supercritical.ActualLowSpaceJ.Positive
import Papers.WP.Proof.Spectral.Supercritical.ComplexStarLowCount.ComplexStarLowCount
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
local instance rawCountDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance rawCountFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


variable [IsFiniteMeasure (ActualPDE.surfaceArea l.group)]

omit [IsFiniteMeasure (ActualPDE.surfaceArea l.group)] in
/-- Actual full-multiplicity positive closed-prefix spectral count is
bounded by the SAME physical retained-star count at BB*Lambda/aa. ALL raw
smoothness/Rayleigh, actual J estimates/injection, mass positivity and finite
complex min-max are produced. No count/spectrum result field is supplied. -/
theorem source_actual_low_count_le_retained_star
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
    (hbracket : 0<Real.sqrt ((1-52*Lambda/gamma)/(1+4*b))-
      Real.sqrt ((2*K/(R0/Real.sqrt (primitivePlanarEffectiveScale g n))+
        4*K*(20*Real.pi*K/(b*gamma)))*Lambda))
 :
    let tau:=R0/Real.sqrt (primitivePlanarEffectiveScale g n)
    let m0:=WP.V5.Stage1.NativeRetainedStar.nativeRetainedRootMass A T AC o X κ l p side b tau
    let m:=WP.V5.Stage1.NativeRetainedStar.nativeRetainedLeafMass A T AC o X κ l p side b tau
    let kap:=WP.V5.Stage1.NativeRetainedStar.nativeRetainedConductance A T AC o X κ l p side b tau
    let aa:=(Real.sqrt ((1-52*Lambda/gamma)/(1+4*b))-
      Real.sqrt ((2*K/tau+4*K*(20*Real.pi*K/(b*gamma)))*Lambda))^2
    let BB:=(1+Real.sqrt (2*tau*(20*Real.pi*K/(b*gamma))))^2
    ActualOperator.lowEnergyMeasure l.group hG {e|e.val≤Lambda}≤
      (WP.V5.Spectral.SupercriticalStar.starPositiveCount m0 m kap (BB*Lambda/aa):ℝ≥0∞) := by
  let : IsFiniteMeasure (ActualPDE.surfaceArea l.group):=
    ⟨lt_top_iff_ne_top.mpr (source_lift_finite_area (B).surface hc l)⟩
  let tau:=R0/Real.sqrt (primitivePlanarEffectiveScale g n)
  let m0:=WP.V5.Stage1.NativeRetainedStar.nativeRetainedRootMass A T AC o X κ l p side b tau
  let m:=WP.V5.Stage1.NativeRetainedStar.nativeRetainedLeafMass A T AC o X κ l p side b tau
  let kap:=WP.V5.Stage1.NativeRetainedStar.nativeRetainedConductance A T AC o X κ l p side b tau
  let aa:=(Real.sqrt ((1-52*Lambda/gamma)/(1+4*b))-
    Real.sqrt ((2*K/tau+4*K*(20*Real.pi*K/(b*gamma)))*Lambda))^2
  let BB:=(1+Real.sqrt (2*tau*(20*Real.pi*K/(b*gamma))))^2
  let J:=rawRetainedJMap A T AC o X κ l p hp b tau side root hG Lambda
  have ha : 0<aa:=sq_pos_of_pos hbracket
  have hBB : 0≤BB:=sq_nonneg _
  have hcutoff : 0≤BB*Lambda/aa:=div_nonneg (mul_nonneg hBB hLambda) ha.le
  have hb : ∀i,H.length (κ i)<b:=fun i=>by have hh:=hlen i;linarith only [hh,hdelta,hb0]
  have hleaves:=WP.V5.Stage1.NativeRetainedStar.actual_native_retained_edge_root_leaf A T AC Cuts C o X κ hκ l hg
    p hp hY root hrootpos side hside hgen b R0 delta hdelta hcollar hQ hlen hX
  have hm0 : 0 < m0:=actual_retained_root_mass_pos A T AC Cuts o X κ hκ l p hp hY side hside hgen
    root hrootpos b tau hb0.le hb hsmall (fun i hi=>(hleaves.1 i hi).1)
  have hm : ∀j,0 < m j:=(actual_selected_masses_conductances_pos A T AC o X κ l p side b tau hb).1
  have hkap : ∀j,0<kap j:=(actual_selected_masses_conductances_pos A T AC o X κ l p side b tau hb).2
  have hinj : Function.Injective J:=source_raw_complete_J_injective A T AC Cuts o X κ hκ l C hg p hp hY side hside hgen
    root hrootpos K hK hcusp b R0 delta hb0 hsmall hdelta hcollar hR0 hQ hlen hX
    hG gamma hgamma hgamma1 hgap Lambda hLambda hsmallLambda hbracket
  have hlow (v) (hv:v∈LinearMap.range J) :
      WP.V5.Spectral.ComplexStar.complexStarEnergy kap v≤
        (BB*Lambda/aa)*WP.V5.Spectral.ComplexStar.complexStarMass m0 m v := by
    obtain ⟨f,rfl⟩:=hv
    have hh:=source_raw_complete_J_mass_energy A T AC Cuts o X κ hκ l C hg p hp hY side hside hgen
      root hrootpos K hK hcusp b R0 delta hb0 hsmall hdelta hcollar hR0 hQ hlen hX
      hG gamma hgamma hgamma1 hgap Lambda hLambda hsmallLambda hbracket.le f
    have hmass : aa*‖(rawToWindow l.group hG Lambda f : ActualPDE.L2Space l.group)‖^2≤
        WP.V5.Spectral.ComplexStar.complexStarMass m0 m (J f) := by
      change _≤ m0*‖J f none‖^2+∑j,m j*‖J f (some j)‖^2
      rw [←complex_star_mass]
      exact hh.1
    have henergy : WP.V5.Spectral.ComplexStar.complexStarEnergy kap (J f)≤BB*
        (WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (rawToWindow l.group hG Lambda f : ActualPDE.L2Space l.group)).toReal := by
      change (∑j,kap j*‖J f (some j)-J f none‖^2)≤_
      rw [←RetainedMeanEnergy.complex_star_energy]
      exact hh.2
    have hr:=(raw_complete_energy_bound (A:=A) (X:=X) (l:=l) (hG:=hG) (t:=Lambda) (ht:=hLambda) (f:=f)).2
    calc
      _≤BB*(WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (rawToWindow l.group hG Lambda f : ActualPDE.L2Space l.group)).toReal:=henergy
      _≤BB*(Lambda*‖(rawToWindow l.group hG Lambda f : ActualPDE.L2Space l.group)‖^2):=
        mul_le_mul_of_nonneg_left hr hBB
      _=(BB*Lambda/aa)*(aa*‖(rawToWindow l.group hG Lambda f : ActualPDE.L2Space l.group)‖^2):=by
        field_simp [ha.ne']
      _≤_:=mul_le_mul_of_nonneg_left hmass hcutoff
  have hd:=WP.V5.Spectral.ComplexStar.complex_star_low_subspace_dimension m0 m kap hm0 hm
    (BB*Lambda/aa) (LinearMap.range J) hlow
  rw [LinearMap.finrank_range_of_inj hinj] at hd
  have hnat : Module.finrank ℂ (rawWindow l.group hG Lambda)-1≤
      WP.V5.Spectral.SupercriticalStar.starLowCount m0 m kap (BB*Lambda/aa) := by omega
  change ActualOperator.lowEnergyMeasure l.group hG {e|e.val≤Lambda}≤
    (WP.V5.Spectral.SupercriticalStar.starPositiveCount m0 m kap (BB*Lambda/aa):ℝ≥0∞)
  rw [WP.V5.Spectral.SupercriticalStar.starPositiveCount_eq_low m0 m kap hm0 hm hkap,
    ←rawWindow_dimension_minus_one_eq_original_count l.group hG Lambda]
  exact_mod_cast hnat

end WP.V5.Stage1.ActualLowSpaceJ
