import Papers.WP.Proof.Local.Targets.MeasuredQuotientDefinitions
import Papers.WP.Proof.Geometry.ProperMeasuredZero.Restrictions

/-! Literal representative independence of the existing measured-ball formula.
No classical source Borel fact is used. -/
noncomputable section
set_option autoImplicit false
open WP.V5.MeasuredGeometry WP.V5.Local.Statements
open scoped NNReal
namespace WP.V5.Local.QuotientClassBorel

theorem measuredBall_mk_proved (X : ProperPointedMeasured) (r : ℝ≥0) :
    measuredBall (toProperGHP X) r = compactBallGHP X r := by
  have he : toProperGHP (Quot.out (toProperGHP X)) = toProperGHP X := Quot.out_eq _
  have hi := (ProperZero.proper_quotient_relation_bridges (Quot.out (toProperGHP X)) X).1.mp he
  exact Quot.sound (ProperZero.measured_closedBall hi r)

theorem measuredBall_quotientClass (C : QuotientClassicalGeometry)
    (Gamma : WP.V5.Local.Representation.SurfaceGroup) (r : ℝ≥0) :
    measuredBall (quotientClass C Gamma) r = quotientBall C Gamma r :=
  measuredBall_mk_proved (quotientPointed C Gamma) r

end WP.V5.Local.QuotientClassBorel
