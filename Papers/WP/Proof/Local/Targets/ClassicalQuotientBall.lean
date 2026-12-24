import Papers.WP.Proof.Local.Targets.MeasuredQuotientDefinitions
import Papers.WP.Proof.Local.BallBorel.FiniteBallApproximation
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups NNReal
open Set MeasureTheory Topology
namespace WP.V5.Local.Statements
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.MeasuredGeometry

theorem measurable_quotientBall (C : QuotientClassicalGeometry) (r : ℝ≥0) :
    Measurable (fun Γ : SurfaceGroup => quotientBall C Γ r) := by
  exact WP.V5.Local.BallBorel.measurable_quotientBall_proved C r


end WP.V5.Local.Statements
