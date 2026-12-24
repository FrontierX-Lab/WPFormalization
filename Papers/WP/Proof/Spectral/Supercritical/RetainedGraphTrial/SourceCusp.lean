import Papers.WP.Proof.Spectral.Supercritical.RetainedGraphTrial.SourceLower
import Papers.WP.Proof.Geometry.ActualGraphTrialMinmax.ActualCuspGraphCount
import Papers.WP.Proof.Local.ActualSourceCuspLabels
import Papers.WP.Proof.Spectral.Supercritical.NativeRetainedStar.RootLeaves
import Papers.WP.Proof.Spectral.Supercritical.ActualLowSpaceJ.Positive
import Papers.WP.Proof.Spectral.Supercritical.PointPrefix.Identity
import Papers.WP.Proof.Spectral.Supercritical.ComplexStarLowCount.ComplexStarConstantLowSpace
import Papers.WP.Proof.Geometry.ActualGraphTrialMinmax.ActualSubquarterGraphCount
import Papers.WP.Proof.Spectral.Supercritical.RetainedGraphTrial.FiniteGraph
import Papers.WP.Proof.Spectral.Supercritical.ActualRetainedMeanMass.Native
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualCoreBaseline
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialCellMass
import Papers.WP.Proof.Spectral.Supercritical.OriginalCollarEnergy.Original

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.Stage1.RetainedGraphTrial
open WP.V5.Task2.CriticalMoving
open WP.Critical WP.V5.DenseGeometry WP.V5.Stage1.ActualLowSpaceJ WP.V5.Spectral.ComplexStar WP.V5.Spectral.SupercriticalStar WP.RandomGeometry WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.NativeRetainedStar WP.V5.Stage1.ActualCoreMean WP.V5.Stage1.ActualRetainedMeanMass WP.V5.Stage1.OriginalCollarEnergy WP.V5.Stage1.FermiCollar WP.V5.Stage1.OriginalNativeSidePairs WP.V5.Stage1.ActualNativeCoreTrace WP.V5.Stage1.OriginalNativeMassPartition WP.V5.Stage1.OriginalNativeBoundarySlots MeasureTheory Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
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
local instance sourceCuspCopyDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance sourceCuspCopyFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


/-! Original normal WP cusp peripherals supply SAME-quotient noncompactness.
No numerical cusp tag is used as a native cusp class. -/
theorem source_wp_retained_star_count_le_actual
    (C : CollarGeometry G H T) (hg : 17≤g)
    (p : Fin (T.cut o).components→ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (side : Fin k→Finset (Fin (T.cut o).components))
    (hside : ∀i,(T.cut o).IsSide i (side i)) (hgen : ∀i,(T.cut o).SideGenus (side i) 0)
    (root : Fin (T.cut o).components) (hrootpos : 0<(T.cut o).genus root)
    (b R0 delta : ℝ) (hb0 : 0<b) (hsmall : b≤(2*Real.exp 1)⁻¹)
    (hdelta : delta≤b/4) (hcollar : delta<2*Real.arsinh 1)
    (hQ : 0<primitivePlanarEffectiveScale g n) (hlen : ∀i,H.length (κ i)≤delta)
    (hX : X∉WP.V5.Stage1.NestedPlanarOrbits.nestedPathEvent T (physicalP*R0) delta)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    {SB : WP.V5.Local.Joint.SourceBundle A AC.complete_domain}
    (W0 : WP.V5.Local.WPSource.ClassicalWPSource SB) (hstable : WP.Stable g n) (hn : 0<n)
    (t : ℝ) (ht : 0<t) (ht4 : t<1/4) :
    let tau:=R0/Real.sqrt (primitivePlanarEffectiveScale g n)
    let m0:=nativeRetainedRootMass A T AC o X κ l p side b tau
    let m:=nativeRetainedLeafMass A T AC o X κ l p side b tau
    let kap:=nativeRetainedConductance A T AC o X κ l p side b tau
    (starPositiveCount m0 m kap t : ℝ≥0∞)≤ActualOperator.lowEnergyMeasure l.group hG {e|e.val≤t} := by
  let cusp:=WP.V5.Local.CoreEndsDictionary.peripheralCuspClass (SB.group g n hstable X) l
    ((W0.typeData g n hstable).sourceCusps X).peripheral ⟨0,hn⟩
  exact source_retained_star_count_le_actual A T AC Cuts o X κ hκ l C hg p hp hY side hside hgen
    root hrootpos b R0 delta hb0 hsmall hdelta hcollar hQ hlen hX hG
    (actual_surface_noncompact_of_cusp_class l.group cusp) t ht ht4

end WP.V5.Stage1.RetainedGraphTrial
