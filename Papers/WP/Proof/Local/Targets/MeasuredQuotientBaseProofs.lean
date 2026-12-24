import Papers.WP.Proof.Local.Targets.MeasuredQuotientDefinitions
import Papers.WP.Proof.Local.Targets.ClassicalQuotientBall
import Papers.WP.Proof.Local.QuotientClassBorel.Restriction
import Papers.WP.Proof.Local.QuotientClassBorel.Borel
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups NNReal
open Set MeasureTheory Topology
namespace WP.V5.Local.Statements
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.MeasuredGeometry

/-- Normal restriction/isometry dictionary. This external proof obligation
does not assert convergence of the paper's random surfaces. -/
theorem measuredBall_mk (X : ProperPointedMeasured) (r : ℝ≥0) :
    measuredBall (toProperGHP X) r = compactBallGHP X r := by
  exact WP.V5.Local.QuotientClassBorel.measuredBall_mk_proved X r

/-- The ordinary PSL quotient-to-unframed-measured-class dictionary. It
forgets the orientation and the frame; no inverse or injectivity is asserted. -/
theorem measurable_quotientClass (C : QuotientClassicalGeometry) :
    Measurable (quotientClass C) := by
  exact WP.V5.Local.QuotientClassBorel.measurable_quotientClass_proved C


end WP.V5.Local.Statements
