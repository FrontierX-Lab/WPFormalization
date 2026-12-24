import Papers.WP.Proof.Geometry.CompactProperEndpoint.MetricTopology
import Papers.WP.Proof.Geometry.CompactProperEndpoint.QuotientMap
import Papers.WP.Proof.Geometry.CompactBallEndpoint.ProperEndpoint
import Mathlib.Topology.Sequences

/-! OWN continuity of the actual quotient observable at the paper's actual
proper-ball endpoint. No Polishness or arbitrary representative selector is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped NNReal Topology
namespace WP.V5.MeasuredGeometry.CompactProper

theorem local_test_continuousAt_proper_ball
    (P : ProperPointedMeasured) (R : ℝ≥0) (hP : Geodesic P.toPointedMeasured)
    (hnull : ∀ r : ℝ≥0, 0 < r → NullRadialBoundary P.toPointedMeasured r)
    (G : ProperGHP → ℝ) (hG : ∀ x y, |G x-G y| ≤ localGHPDistance x y) :
    ContinuousAt (fun q : CompactGHP => G (compactToProperClass q))
      (toCompactGHP (P.closedBall R)) := by
  let _ : MetricSpace CompactGHP := compactClassMetric
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro u hu
  choose Xn hXn using (fun n => Quot.exists_rep (u n))
  have hd := (tendsto_iff_dist_tendsto_zero).mp hu
  have heq : (fun n => dist (u n) (toCompactGHP (P.closedBall R))) =
      (fun n => compactGHP (Xn n).toPointedMeasured (P.closedBall R).toPointedMeasured) := by
    funext n
    change compactGHPDistance (u n) (toCompactGHP (P.closedBall R)) = _
    rw [←hXn n]
    exact CompactGHPQuotient.representative_inf_eq (Xn n) (P.closedBall R)
  rw [heq] at hd
  have ht := BallEndpoint.compact_limit_proper_ball_local_test Xn P R hP hnull hd G hG
  have heq' : (fun n => G (toProperGHP (Xn n).toProper)) =
      ((fun q : CompactGHP => G (compactToProperClass q)) ∘ u) := by
    funext n
    change G (toProperGHP (Xn n).toProper) = G (compactToProperClass (u n))
    rw [←hXn n]
    rfl
  rw [heq'] at ht
  exact ht

end WP.V5.MeasuredGeometry.CompactProper
