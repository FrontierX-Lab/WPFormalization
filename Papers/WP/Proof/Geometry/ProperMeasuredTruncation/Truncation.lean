import Papers.WP.Proof.Geometry.ProperMeasuredTruncation.NestedBalls
import Papers.WP.Proof.Geometry.ProperMeasuredTruncation.TailBound
import Papers.WP.Proof.Geometry.ProperMeasuredZero.Restrictions
import Papers.WP.Proof.Geometry.CompactGHPMetric.Pairing

/-! The author's exact actual-ball truncation estimate on full proper pointed
measured spaces, including nonlength spaces, zero measures and off-support roots. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped NNReal
namespace WP.V5.MeasuredGeometry.ProperTruncation

theorem nested_ball_ghp_zero (X : ProperPointedMeasured) (r R : ℝ≥0) (hr : r ≤ R) :
    compactGHP (closedBallSpace X.toPointedMeasured r)
      (closedBallSpace (X.closedBall R).toProper.toPointedMeasured r) = 0 := by
  exact compact_ghp_zero_of_rooted_measured_isometry (X.closedBall r)
    ((X.closedBall R).toProper.closedBall r)
    (nested_closedBall_measured_isometry X.toPointedMeasured r R hr)

/-- Full unchanged original telescope: both the raw local distance and every
1-Lipschitz observable on the genuine proper measured isometry quotient. -/
theorem localGHP_ball_truncation_proved (X : ProperPointedMeasured) (R : ℝ≥0) :
    localGHP X (X.closedBall R).toProper ≤ Real.exp (-(R : ℝ)) ∧
    ∀ G : ProperGHP → ℝ,
      (∀ x y, |G x - G y| ≤ localGHPDistance x y) →
      |G (toProperGHP X) - G (toProperGHP (X.closedBall R).toProper)| ≤
        Real.exp (-(R : ℝ)) := by
  have hb : localGHP X (X.closedBall R).toProper ≤ Real.exp (-(R : ℝ)) := by
    apply capped_exp_tail_le
      (fun r => compactGHP (closedBallSpace X.toPointedMeasured r)
        (closedBallSpace (X.closedBall R).toProper.toPointedMeasured r))
      (ProperCosts.ball_ghp_measurable X (X.closedBall R).toProper)
    · exact fun r => compact_ghp_nonneg (X.closedBall r) ((X.closedBall R).toProper.closedBall r)
    · exact fun r hr => nested_ball_ghp_zero X r R hr
  refine ⟨hb, ?_⟩
  intro G hG
  calc
    |G (toProperGHP X) - G (toProperGHP (X.closedBall R).toProper)| ≤
        localGHPDistance (toProperGHP X) (toProperGHP (X.closedBall R).toProper) := hG _ _
    _ = localGHP X (X.closedBall R).toProper :=
      ProperZero.properGHP_representative_inf_eq X (X.closedBall R).toProper
    _ ≤ Real.exp (-(R : ℝ)) := hb

end WP.V5.MeasuredGeometry.ProperTruncation
