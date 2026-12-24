import Papers.WP.Proof.Geometry.CompactBallEndpoint.RadialInheritance
import Papers.WP.Proof.Geometry.CompactBallRestriction.Convergence
import Papers.WP.Proof.Geometry.ProperBallDominatedConvergence
import Papers.WP.Proof.Geometry.ProperMeasuredZero.Restrictions

/-! OWN AppendixY.7 compact-to-local continuity at the genuine ball B_R(P).
The ball is only proved ROOT-geodesic; it is not declared globally geodesic. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory
open scoped NNReal Topology
namespace WP.V5.MeasuredGeometry.BallEndpoint

theorem compact_limit_proper_ball_localGHP (Xn : ℕ → CompactPointedMeasured)
    (P : ProperPointedMeasured) (R : ℝ≥0) (hP : Geodesic P.toPointedMeasured)
    (hnull : ∀ r : ℝ≥0, 0 < r → NullRadialBoundary P.toPointedMeasured r)
    (hconv : Tendsto (fun n => compactGHP (Xn n).toPointedMeasured
      (P.closedBall R).toPointedMeasured) atTop (𝓝 0)) :
    Tendsto (fun n => localGHP (Xn n).toProper (P.closedBall R).toProper)
      atTop (𝓝 0) := by
  have hballs : ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0),
      Tendsto (fun n => compactGHP
        (closedBallSpace (Xn n).toPointedMeasured r.toNNReal)
        (closedBallSpace (P.closedBall R).toPointedMeasured r.toNNReal)) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r.toNNReal := Real.toNNReal_pos.mpr hr
    exact CompactBallRestriction.compact_ball_restriction_rooted Xn (P.closedBall R)
      r.toNNReal hr' (rooted_geodesic_proper_ball P hP R)
      (nullRadialBoundary_closedBall P.toPointedMeasured R r.toNNReal (hnull _ hr')) hconv
  exact ProperCosts.ball_ghp_integral_tendsto_zero (fun n => (Xn n).toProper)
    (P.closedBall R).toProper hballs

theorem compact_limit_proper_ball_local_test (Xn : ℕ → CompactPointedMeasured)
    (P : ProperPointedMeasured) (R : ℝ≥0) (hP : Geodesic P.toPointedMeasured)
    (hnull : ∀ r : ℝ≥0, 0 < r → NullRadialBoundary P.toPointedMeasured r)
    (hconv : Tendsto (fun n => compactGHP (Xn n).toPointedMeasured
      (P.closedBall R).toPointedMeasured) atTop (𝓝 0))
    (G : ProperGHP → ℝ)
    (hG : ∀ x y, |G x-G y| ≤ localGHPDistance x y) :
    Tendsto (fun n => G (toProperGHP (Xn n).toProper)) atTop
      (𝓝 (G (toProperGHP (P.closedBall R).toProper))) := by
  have hloc := compact_limit_proper_ball_localGHP Xn P R hP hnull hconv
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hloc.eventually (Iio_mem_nhds hε)] with n hn
  rw [Real.dist_eq]
  exact (hG _ _).trans_lt (by
    rw [ProperZero.properGHP_representative_inf_eq]
    exact hn)

end WP.V5.MeasuredGeometry.BallEndpoint
