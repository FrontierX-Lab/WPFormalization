import Papers.WP.Proof.Spectral.Supercritical.ActualCoreMean.Vector
import Papers.WP.Proof.Geometry.ActualCutTrimmedMass.ActualFiniteTrimmedArea
import Papers.WP.Proof.Geometry.ActualCutRestrictionH1.ActualClosedCutArea
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ComponentImages
import Papers.WP.Proof.RandomGeometry.PlanarCutTreeOrientation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.ActualCoreMean
open WP.RandomGeometry WP.Critical
open Set MeasureTheory WP.V5.Stage1.FermiCollar WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
    (A:AmbientRealization H)(T:MulticurveTopology.{u,v,w,z} G H)(AC:AmbientCurveCompatibility A T)
    {g n k:ℕ}(o:T.Orbit g n k)(X:G.Moduli g n (fun _=>0))
    (kappa:Fin k→ H.Primitive g n X)(ho:T.orbitMem o X kappa)
    (l:SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B"=>A.model g n X
local notation "hc"=>AC.complete_domain g n X
local instance coreMeanNativeDiscrete : DiscreteTopology l.group:=source_lift_discrete (B).surface l
local instance coreMeanNativeFree : IsCancelSMul l.group ℍ:=source_lift_free (B).surface l
local notation "F"=>cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa)



/-- The literal masked measure already used by the physical native masses. -/
def nativeMaskedMeasure (p : Fin (T.cut o).components → ℍ) (b : ℝ)
    (v : Fin (T.cut o).components) : Measure
      (ConvexDomain.Space (pieceGroup l.group F (p v)) (pieceDomain l.group F (p v))) :=
  (ConvexDomain.canonicalArea (pieceGroup l.group F (p v)) (pieceDomain l.group F (p v))).restrict
    ((closedPieceAmbientMap l.group F (p v)) ⁻¹' actualTrimmedAmbient l.group F b)

theorem nativeMaskedMeasure_finite (p : Fin (T.cut o).components → ℍ)
    (hp : ∀c,p c∈cutOpen l.group F) (b : ℝ) (v : Fin (T.cut o).components) :
    IsFiniteMeasure (nativeMaskedMeasure A T AC o X kappa l p b v) := by
  constructor
  change ((ConvexDomain.canonicalArea (pieceGroup l.group F (p v))
    (pieceDomain l.group F (p v))).restrict
      ((closedPieceAmbientMap l.group F (p v)) ⁻¹' actualTrimmedAmbient l.group F b)) Set.univ<⊤
  rw [Measure.restrict_apply_univ,
    (actual_closed_cut_measurePreserving l.group F (p v) (hp v)).measure_preimage
      (actualTrimmedAmbient_measurable l.group F b).nullMeasurableSet,
    Measure.restrict_apply (actualTrimmedAmbient_measurable l.group F b)]
  exact lt_of_le_of_lt (measure_mono (subset_univ _))
    (lt_top_iff_ne_top.mpr (source_lift_finite_area (B).surface hc l))

/-- All original component means form ONE complex-linear map. -/
def nativeMeanMap (p : Fin (T.cut o).components → ℍ)
    (hp : ∀c,p c∈cutOpen l.group F) (b : ℝ) :
    (∀v,Lp ℂ 2 (nativeMaskedMeasure A T AC o X kappa l p b v)) →ₗ[ℂ]
      (Fin (T.cut o).components → ℂ) := by
  letI := nativeMaskedMeasure_finite A T AC o X kappa l p hp b
  exact meanFamilyMap (nativeMaskedMeasure A T AC o X kappa l p b)

theorem nativeMeanMap_apply (p : Fin (T.cut o).components → ℍ)
    (hp : ∀c,p c∈cutOpen l.group F) (b : ℝ)
    (u : ∀v,Lp ℂ 2 (nativeMaskedMeasure A T AC o X kappa l p b v))
    (v : Fin (T.cut o).components) :
    nativeMeanMap A T AC o X kappa l p hp b u v=
      ⨍ x,u v x ∂nativeMaskedMeasure A T AC o X kappa l p b v := rfl

/-- The exact physical mass of the SAME masked original caller. -/
theorem nativeMaskedMeasure_mass (p : Fin (T.cut o).components → ℍ) (b : ℝ)
    (v : Fin (T.cut o).components) :
    (nativeMaskedMeasure A T AC o X kappa l p b v).real Set.univ=
      (ConvexDomain.canonicalArea (pieceGroup l.group F (p v)) (pieceDomain l.group F (p v))
        ((closedPieceAmbientMap l.group F (p v)) ⁻¹' actualTrimmedAmbient l.group F b)).toReal := by
  rw [measureReal_def,nativeMaskedMeasure,Measure.restrict_apply_univ]

/-- Actual masked core masses times mean squares are bounded by their
actual L2 masses, without assumed mean/energy domination. -/
theorem original_native_mean_mass_jensen (p : Fin (T.cut o).components → ℍ)
    (hp : ∀c,p c∈cutOpen l.group F) (b : ℝ)
    (u : ∀v,Lp ℂ 2 (nativeMaskedMeasure A T AC o X kappa l p b v)) :
    (∑v,(ConvexDomain.canonicalArea (pieceGroup l.group F (p v)) (pieceDomain l.group F (p v))
      ((closedPieceAmbientMap l.group F (p v)) ⁻¹' actualTrimmedAmbient l.group F b)).toReal*
        ‖nativeMeanMap A T AC o X kappa l p hp b u v‖^2)≤
      ∑v,∫ x,‖u v x‖^2 ∂nativeMaskedMeasure A T AC o X kappa l p b v := by
  let := nativeMaskedMeasure_finite A T AC o X kappa l p hp b
  simpa only [nativeMaskedMeasure_mass,nativeMeanMap] using
    meanFamily_mass_jensen (nativeMaskedMeasure A T AC o X kappa l p b) u

/-- The genuine source coordinate map J keeps exactly the root and the
chosen retained edge's original child. No injectivity or energy bound is a field. -/
def nativeRetainedMeanMap (p : Fin (T.cut o).components → ℍ)
    (hp : ∀c,p c∈cutOpen l.group F) (b : ℝ)
    (root : Fin (T.cut o).components) (retained : Finset (Fin k))
    (side : Fin k → Finset (Fin (T.cut o).components)) :
    (∀v,Lp ℂ 2 (nativeMaskedMeasure A T AC o X kappa l p b v)) →ₗ[ℂ]
      (Option {e : Fin k // e∈retained} → ℂ) :=
  (rootLeafLinearMap root (fun e : {e : Fin k // e∈retained}=>
    PlanarCut.childEnd (T.cut o) side e.val)).comp (nativeMeanMap A T AC o X kappa l p hp b)

end WP.V5.Stage1.ActualCoreMean
