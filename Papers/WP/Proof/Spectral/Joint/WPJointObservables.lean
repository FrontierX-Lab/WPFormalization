import Papers.WP.Proof.Spectral.Joint.MarkedResolvent
import Papers.WP.Proof.Spectral.Joint.SourceLiftCompatibility
import Papers.WP.Proof.Local.Joint.SourceBundle

/-! The spectral random variables live on the original G.Moduli and use its
original normalized G.wpMeasure. The PSL group is the canonical source deck
preimage in SourceBundle, not another freely chosen random group.
No existence of the joint realization is asserted by these specifications. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Task2.CriticalMoving.Joint
open Set MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.External
open WP.External.HyperbolicPacking
universe u v w a b

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hc : WP.V5.Local.Joint.CompleteAmbient A}
  (B : WP.V5.Local.Joint.SourceBundle A hc)

/-- Unconstructed ordinary common lift and analytic-family specification.
The actual subgroup at X is fixed from A's own deck action by B.group.
All spectral observables below are definitions, not fields of this record. -/
structure SpectralSourceSpecification where
  family : ∀ g n (hs : WP.Stable g n), LiftedFamily (B.group g n hs)
  marked : ∀ g n (hs : WP.Stable g n),
    MarkedResolventSpecification.{v,a,b} (family g n hs)

/-- Convenient constructor using the same fixed source group, pointwise coherent
SL lifts and ordinary proof certificates. It constructs no lift existence proof. -/
def sourceLiftedFamily (g n : ℕ) (hs : WP.Stable g n)
    (lift : ∀ X : G.Moduli g n (fun _ => 0), SL2Lift (Deck (B.group g n hs X)))
    [∀ X, DiscreteTopology (lift X).group] [∀ X, IsCancelSMul (lift X).group ℍ]
    (hgraph : ∀ X, PartialSpectral.GraphSingleValued
      (ActualOperator.closedDifferentialGraph (lift X).group)) :
    LiftedFamily (B.group g n hs) where
  lift := lift
  geometry := B.geometry g n hs
  cofinite := B.cofinite g n hs
  graph := hgraph

/-- ONE original WP surface X supplies both the full low measure and its gap. -/
def wpJointVariable (g n : ℕ) (hs : WP.Stable g n)
    (F : LiftedFamily (B.group g n hs)) :
    G.Moduli g n (fun _ => 0) → Measure ActualOperator.LowEnergy × ℝ :=
  actualJointVariable F

/-- This probability is a direct pushforward of the original WP law by that
same actual joint variable. Its Borel proof is an explicit ordinary input. -/
def wpJointLaw (g n : ℕ) (hs : WP.Stable g n)
    (F : LiftedFamily (B.group g n hs))
    (_hMeas : SpectralObservableSpecification F)
    (hpos : G.wpMeasure g n (fun _ => 0) univ ≠ 0) :
    ProbabilityMeasure (Measure ActualOperator.LowEnergy × ℝ) := by
  letI := wpProbability_isProbabilityMeasure G g n hs hpos
  exact ((wpProbability G g n).toProbabilityMeasure).map (wpJointVariable B g n hs F)

theorem wpJointLaw_toMeasure (g n : ℕ) (hs : WP.Stable g n)
    (F : LiftedFamily (B.group g n hs)) (hMeas : SpectralObservableSpecification F)
    (hpos : G.wpMeasure g n (fun _ => 0) univ ≠ 0) :
    (wpJointLaw B g n hs F hMeas hpos : Measure _) =
      (wpProbability G g n).map (wpJointVariable B g n hs F) := rfl

theorem wpJoint_hasLaw (g n : ℕ) (hs : WP.Stable g n)
    (F : LiftedFamily (B.group g n hs)) (hMeas : SpectralObservableSpecification F)
    (hpos : G.wpMeasure g n (fun _ => 0) univ ≠ 0) :
    HasLaw (wpJointVariable B g n hs F) (wpJointLaw B g n hs F hMeas hpos)
      (wpProbability G g n) := by
  change HasLaw (wpJointVariable B g n hs F)
    ((wpProbability G g n).map (wpJointVariable B g n hs F)) _
  exact hasLaw_map (actualJoint_measurable F hMeas).aemeasurable

/-- The ordinary marked criterion is kept as a theorem: no definition invokes
this temporary classical admission or manufactures a WP realization. -/
theorem wpJointVariable_measurable (g n : ℕ) (hs : WP.Stable g n)
    (F : LiftedFamily (B.group g n hs))
    (R : MarkedResolventSpecification.{v,a,b} F) :
    Measurable (wpJointVariable B g n hs F) :=
  actualJoint_measurable F (spectralObservable_of_markedResolvent F R)

/-- Actual SL holonomy and axis of the existing WP primitive curve. -/
def wpCurveLift (g n : ℕ) (hs : WP.Stable g n)
    (F : LiftedFamily (B.group g n hs)) (X : G.Moduli g n (fun _ => 0))
    (γ : H.Primitive g n X) : SLAxis (F.lift X) :=
  liftAxis (B.group g n hs X) (F.lift X) (B.curveAxis g n hs X γ)

theorem wpCurveLift_period (g n : ℕ) (hs : WP.Stable g n)
    (F : LiftedFamily (B.group g n hs)) (X : G.Moduli g n (fun _ => 0))
    (γ : H.Primitive g n X) :
    (wpCurveLift B g n hs F X γ).period = H.length γ :=
  B.curveAxis_length g n hs X γ

/-- The SAME pre-existing ambient surface is the target of this canonical
SL quotient isometry, fixed on all universal-cover representatives. -/
def wpSlSourceIsometry (g n : ℕ) (hs : WP.Stable g n)
    (F : LiftedFamily (B.group g n hs)) (X : G.Moduli g n (fun _ => 0)) :
    SLQuotient (B.group g n hs X) (F.lift X) ≃ᵢ (A.model g n X).surface.Point :=
  slSourceIsometry (A.model g n X).surface (hc g n X)
    (B.regularity g n hs X) (F.lift X)

theorem wpSlSource_area (g n : ℕ) (hs : WP.Stable g n)
    (F : LiftedFamily (B.group g n hs)) (X : G.Moduli g n (fun _ => 0)) :
    MeasurePreserving (wpSlSourceIsometry B g n hs F X)
      (ActualPDE.surfaceArea (F.lift X).group) (A.model g n X).surface.area :=
  slSource_area (A.model g n X).surface (hc g n X) (B.regularity g n hs X)
    (F.lift X) (B.geometry g n hs X) (B.areaCompatibility g n hs X)

theorem wpCurveLift_trace (g n : ℕ) (hs : WP.Stable g n)
    (F : LiftedFamily (B.group g n hs)) (X : G.Moduli g n (fun _ => 0))
    (γ : H.Primitive g n X) :
    wpSlSourceIsometry B g n hs F X ''
      (WP.Geometry.HyperbolicModel.OrbitSurface.projection (F.lift X).group ''
        range (wpCurveLift B g n hs F X γ).axis) =
      (A.model g n X).curves.trace (A.primitiveEquiv g n X γ) := by
  rw [Set.image_image]
  rfl

theorem wpCurveLift_translationLength (g n : ℕ) (hs : WP.Stable g n)
    (F : LiftedFamily (B.group g n hs)) (X : G.Moduli g n (fun _ => 0))
    (haxis : WP.V5.Local.Joint.AxisPeriodTranslationLength (B.group g n hs X))
    (γ : H.Primitive g n X) :
    H.length γ = WP.Geometry.HyperbolicModel.Axial.translationLength
      ((wpCurveLift B g n hs F X γ).deck : SL(2, ℝ)) := by
  rw [← wpCurveLift_period B g n hs F X γ]
  exact liftAxis_translationLength (B.group g n hs X) (F.lift X) haxis _

end WP.V5.Task2.CriticalMoving.Joint
