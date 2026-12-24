import Papers.WP.Proof.Local.Targets.MeasuredQuotientDefinitions
import Papers.WP.Proof.Local.Targets.ClassicalQuotientBall
import Papers.WP.Proof.Local.Targets.MeasuredQuotientBaseProofs
import Papers.WP.Proof.Local.AreaRootedBalls.RootBall
import Papers.WP.Proof.Geometry.ProperClosedBallBorel
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups NNReal
open Set MeasureTheory Topology
namespace WP.V5.Local.Statements
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.MeasuredGeometry

/-- Point rerooting on one fixed actual surface is Borel into actual compact
measured-isometry classes. This supplies all bounded Borel ball tests. -/
theorem measurable_quotientBallAt (C : QuotientClassicalGeometry)
    (Γ : SurfaceGroup) (r : ℝ≥0) :
    Measurable (fun p : OrbitSurface Γ => quotientBallAt C Γ p r) := by
  exact WP.V5.Local.AreaRootedBalls.measurable_quotientBallAt_proved C Γ r

theorem measurable_hyperbolicQuotientClass (C : QuotientClassicalGeometry) :
    Measurable (hyperbolicQuotientClass C) := by
  exact (measurable_quotientClass C).subtype_mk

/-- At a fixed radius the whole measured ball is Borel in the unframed
pointed hyperbolic quotient class. -/
theorem measurable_hyperbolicBall (C : QuotientClassicalGeometry) (r : ℝ≥0) :
    Measurable (fun x : HyperbolicClass C => hyperbolicBall C x r) := by
  change Measurable
    ((fun y : ProperGHP => compactBallGHP (Quot.out y) r) ∘
      (Subtype.val : HyperbolicClass C → ProperGHP))
  exact (measurable_properClosedBall r).comp measurable_subtype_coe


end WP.V5.Local.Statements
