import Papers.WP.Proof.Spectral.Supercritical.ActualRetainedJNorm.Whole
import Papers.WP.Proof.Spectral.RawLowSpace.Mass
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
local instance rawJDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance rawJFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


variable [IsFiniteMeasure (ActualPDE.surfaceArea l.group)]

/-- Restrict the UNIQUE actual mean map to the FULL original positive
window plus literal constant, through the genuine raw-to-L2 equivalence. -/
def rawRetainedJMap
    (p : Fin (T.cut o).components→ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (b tau : ℝ) (side : Fin k→Finset (Fin (T.cut o).components))
    (root : Fin (T.cut o).components)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group)) (t : ℝ) :
    rawWindow l.group hG t→ₗ[ℂ]
      (Option (Fin (WP.V5.Stage1.RetainedCapBudget.retainedSourceEdges A T AC o X κ l p side
        (actualTrimmedAmbient l.group F b) b tau).card)→ℂ) :=
  (ambientOrderedRetainedMeanMap A T AC o X κ l p hp b tau side root).comp
    ((windowPlusConstant l.group hG t).subtype.comp (rawToWindow l.group hG t))

theorem rawRetainedJMap_apply
    (p : Fin (T.cut o).components→ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (b tau : ℝ) (side : Fin k→Finset (Fin (T.cut o).components))
    (root : Fin (T.cut o).components)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (t : ℝ) (f : rawWindow l.group hG t) :
    rawRetainedJMap A T AC o X κ l p hp b tau side root hG t f=
      ambientOrderedRetainedMeanMap A T AC o X κ l p hp b tau side root
        ((rawWindow_smooth l.group hG t f).2.toLp f.val) := rfl

/-- The literal complete actual low space supplies its finite energy and
Rayleigh bound, without an assumed low-family/error/count field. -/
theorem raw_complete_energy_bound
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (t : ℝ) (ht : 0≤t) (f : rawWindow l.group hG t) :
    WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG ((rawWindow_smooth l.group hG t f).2.toLp f.val)<⊤ ∧
      (WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG ((rawWindow_smooth l.group hG t f).2.toLp f.val)).toReal≤
        t*‖(rawWindow_smooth l.group hG t f).2.toLp f.val‖^2 := by
  have he:=rawWindow_rayleigh l.group hG t ht f
  have hfinite : ENNReal.ofReal t*ENNReal.ofReal (‖(rawWindow_smooth l.group hG t f).2.toLp f.val‖^2)≠⊤:=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ⟨lt_of_le_of_lt he (lt_top_iff_ne_top.mpr hfinite),?_⟩
  have hr:=ENNReal.toReal_mono hfinite he
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal ht,ENNReal.toReal_ofReal (sq_nonneg _)] using hr

end WP.V5.Stage1.ActualLowSpaceJ
