import Papers.WP.Proof.RandomGeometry.V5BCNative.InfiniteGraftBorel.Families
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftQuotientBallTransfer.Pointed
import Papers.WP.Proof.Local.AreaRootedClasses.ReRooting
import Papers.WP.Proof.Local.QuotientClassBorel.Borel

/-! The SAME original complete SeparationQuotient graft with its stored
area point and unnormalized triangle-area measure is an actual Borel class. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.InfiniteGraftBorel
open MeasureTheory Set Common VertexRoot GraftRealizationProposal GraftQuotientBallTransfer
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.MeasuredGeometry

def nativeClass (C : QuotientClassicalGeometry) (d : InfiniteStarSeed)
    (R : GraftDevelopingRealization (infiniteGraftedData d)) : ProperGHP :=
  toProperGHP (quotientPointedAt C (actualGraftGroup R.atlas R.holonomy)
    (projection (actualGraftGroup R.atlas R.holonomy) (seedPoint d)))

theorem nativeClass_eq_reframed (C : QuotientClassicalGeometry) (d : InfiniteStarSeed)
    (R : GraftDevelopingRealization (infiniteGraftedData d)) :
    nativeClass C d R=quotientClass C (WP.V5.Local.TupleIntegral.reframedSurface
      (actualGraftGroup R.atlas R.holonomy) (graftRootFrame (infiniteGraftedData d))) :=
  (AreaRootedClasses.quotientClass_modelFrame_eq_rootAt C (actualGraftGroup R.atlas R.holonomy)
    (seedPoint d,0)).symm

theorem measurable_nativeClass_family {A : Type*} [MeasurableSpace A]
    (C : QuotientClassicalGeometry) (d : A → InfiniteStarSeed) (hd : Measurable d)
    (R : ∀a,GraftDevelopingRealization (infiniteGraftedData (d a))) :
    Measurable (fun a => nativeClass C (d a) (R a)) := by
  simp_rw [nativeClass_eq_reframed]
  exact (QuotientClassBorel.measurable_quotientClass_proved C).comp
    (measurable_actualRootedSurface_family d hd R)

theorem graftClass_eq_native (C : QuotientClassicalGeometry) (d : InfiniteStarSeed)
    (R : GraftDevelopingRealization (infiniteGraftedData d)) :
    toProperGHP (graftProper (infiniteGraftedData d) R)=nativeClass C d R :=
  Quot.sound (r := fun X Y : ProperPointedMeasured =>
    RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured)
    (actual_realization_rooted_measure_isometry C (infiniteGraftedData d) R)

theorem measurable_actualGraftClass_family {A : Type*} [MeasurableSpace A]
    (C : QuotientClassicalGeometry) (d : A → InfiniteStarSeed) (hd : Measurable d)
    (R : ∀a,GraftDevelopingRealization (infiniteGraftedData (d a))) :
    Measurable (fun a => toProperGHP (graftProper (infiniteGraftedData (d a)) (R a))) := by
  simp_rw [graftClass_eq_native C]
  exact measurable_nativeClass_family C d hd R

end WP.V5.Brownian.BC.InfiniteGraftBorel
