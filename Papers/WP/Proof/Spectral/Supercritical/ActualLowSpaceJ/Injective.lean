import Papers.WP.Proof.Spectral.Supercritical.ActualLowSpaceJ.Comparison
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
local instance rawInjectionDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance rawInjectionFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


variable [IsFiniteMeasure (ActualPDE.surfaceArea l.group)]

/-- The actual raw-to-J map is injective on the COMPLETE positive window
PLUS literal constant, from the strict numerical bracket. No injection,
dimension or spectral matching conclusion is a field. -/
theorem source_raw_complete_J_injective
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
    Function.Injective (rawRetainedJMap A T AC o X κ l p hp b
      (R0/Real.sqrt (primitivePlanarEffectiveScale g n)) side root hG Lambda) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro f hf
  have hz : rawRetainedJMap A T AC o X κ l p hp b
      (R0/Real.sqrt (primitivePlanarEffectiveScale g n)) side root hG Lambda f=0:=hf
  have hm:=(source_raw_complete_J_mass_energy A T AC Cuts o X κ hκ l C hg p hp hY side hside hgen
    root hrootpos K hK hcusp b R0 delta hb0 hsmall hdelta hcollar hR0 hQ hlen hX
    hG gamma hgamma hgamma1 hgap Lambda hLambda hsmallLambda hbracket.le f).1
  simp only [hz,WP.V5.Spectral.SupercriticalStar.starMass,Pi.zero_apply,Complex.zero_re,Complex.zero_im,
    zero_pow (by decide : 2≠0),mul_zero,Finset.sum_const_zero,add_zero] at hm
  have hnorm : ‖(rawToWindow l.group hG Lambda f : ActualPDE.L2Space l.group)‖^2=0 := by
    nlinarith only [hm,sq_pos_of_pos hbracket,sq_nonneg ‖(rawToWindow l.group hG Lambda f : ActualPDE.L2Space l.group)‖]
  have hw : rawToWindow l.group hG Lambda f=0 :=
    Subtype.ext ((norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)))
  have hfzero : f=0 :=(rawToWindow_bijective l.group hG Lambda).1
    (hw.trans (map_zero (rawToWindow l.group hG Lambda)).symm)
  simpa using hfzero

end WP.V5.Stage1.ActualLowSpaceJ
