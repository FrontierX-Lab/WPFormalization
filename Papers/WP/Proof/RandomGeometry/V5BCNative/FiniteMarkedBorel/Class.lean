import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteMarkedBorel.Coordinates
import Papers.WP.Proof.Local.AreaRootedClasses.ReRooting
import Papers.WP.Proof.Local.QuotientClassBorel.Borel
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftQuotientBallTransfer.Pointed

/-! The SAME original selected area point gives a Borel actual proper
measured quotient class. The frame is forgotten; no IRS/Palm law is claimed. -/
noncomputable section
open scoped UpperHalfPlane
namespace WP.V5.Brownian.BC.FiniteMarkedBorel
open MeasureTheory WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.Statements WP.V5.MeasuredGeometry

def finiteMarkedClass (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (q : StrictMarkedCode) : ProperGHP :=
  toProperGHP (quotientPointedAt C (markedGroup F q)
    (projection (markedGroup F q) (developedPoint F q)))

theorem finiteMarkedClass_eq_reframed (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    finiteMarkedClass C F q = quotientClass C (markedRootedSurface F q) :=
  (AreaRootedClasses.quotientClass_modelFrame_eq_rootAt C
    (markedGroup F q) (developedPoint F q,0)).symm

@[fun_prop] theorem measurable_finiteMarkedClass (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) : Measurable (finiteMarkedClass C F) := by
  change Measurable (fun q : StrictMarkedCode => finiteMarkedClass C F q)
  simp_rw [finiteMarkedClass_eq_reframed]
  exact (QuotientClassBorel.measurable_quotientClass_proved C).comp (measurable_markedRootedSurface F)

def finiteCodeProper (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    ProperPointedMeasured where
  toPointedMeasured := GraftQuotientBallTransfer.codeMarkedPointed q.val (markedRealization F q)
  proper := (markedRealization F q).regular.proper
  locallyFinite := (markedRealization F q).regular.locallyFinite

theorem finiteCodeClass_eq_native (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    toProperGHP (finiteCodeProper F q) = finiteMarkedClass C F q :=
  Quot.sound (r := fun X Y : ProperPointedMeasured =>
    RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured)
    (GraftQuotientBallTransfer.actual_code_realization_rooted_measure_isometry C q.val
      (markedRealization F q))

@[fun_prop] theorem measurable_finiteCodeClass (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) :
    Measurable (fun q => toProperGHP (finiteCodeProper F q)) := by
  simp_rw [finiteCodeClass_eq_native C F]
  exact measurable_finiteMarkedClass C F

end WP.V5.Brownian.BC.FiniteMarkedBorel
