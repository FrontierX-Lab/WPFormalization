import Papers.WP.Proof.Geometry.CompactProperContinuity.Functor
import Papers.WP.Proof.Local.QuotientClassBorel.Restriction
import Papers.WP.Proof.Geometry.ProperMeasuredTruncation.Truncation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactProper
  WP.V5.MeasuredGeometry.CompactGlobal
open Filter
open scoped Topology NNReal
namespace WP.V5.Local.QuotientClassBorel

theorem ballClass_toProper_tendsto (X : ProperPointedMeasured) :
    Tendsto (fun n : ℕ => compactToProperClass (compactBallGHP X (n : ℝ≥0)))
      atTop (𝓝 (toProperGHP X)) := by
  let _ : MetricSpace ProperGHP := properClassMetric
  apply (tendsto_iff_dist_tendsto_zero).mpr
  have hbound : ∀ n : ℕ,
      dist (compactToProperClass (compactBallGHP X (n : ℝ≥0))) (toProperGHP X) ≤
        Real.exp (-(n : ℝ)) := by
    intro n
    change localGHPDistance (compactToProperClass (toCompactGHP (X.closedBall (n : ℝ≥0))))
      (toProperGHP X) ≤ _
    rw [compactToProperClass_mk,ProperZero.properGHP_representative_inf_eq,ProperZero.localGHP_symm]
    exact (ProperTruncation.localGHP_ball_truncation_proved X (n : ℝ≥0)).1
  exact squeeze_zero (fun _ => dist_nonneg) hbound
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)

end WP.V5.Local.QuotientClassBorel
