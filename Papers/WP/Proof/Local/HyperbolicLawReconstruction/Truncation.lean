import Papers.WP.Proof.Local.Targets.MeasuredQuotients
import Papers.WP.Proof.Geometry.CompactProperContinuity.Functor
import Papers.WP.Proof.Geometry.ProperMeasuredTruncation.Truncation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter Metric
open scoped Topology NNReal BoundedContinuousFunction
namespace WP.V5.Local.HyperbolicLaw
open WP.V5.Local.Statements WP.V5.MeasuredGeometry
open WP.V5.MeasuredGeometry.CompactProper

/-- Actual unnormalized integer ball, viewed as a proper measured class.
No representative is chosen in this definition. -/
def integerTruncation (C : QuotientClassicalGeometry) (N : ℕ) (x : HyperbolicClass C) : ProperGHP :=
  compactToProperClass (hyperbolicBall C x (N : ℝ≥0))

@[fun_prop] theorem measurable_integerTruncation (C : QuotientClassicalGeometry) (N : ℕ) :
    Measurable (integerTruncation C N) :=
  CompactGlobal.measurable_compactToProperClass.comp (measurable_hyperbolicBall C N)

/-- The proven proper/nonlength truncation estimate supplies an actual
pointwise limit. Quot.out is used only in this deterministic proof, never as
a purported measurable choice. -/
theorem integerTruncation_tendsto (C : QuotientClassicalGeometry) (x : HyperbolicClass C) :
    Tendsto (fun N : ℕ => integerTruncation C N x) atTop (𝓝 x.val) := by
  let _ : MetricSpace ProperGHP := CompactGlobal.properClassMetric
  have hb : ∀ N : ℕ, dist x.val (integerTruncation C N x) ≤ Real.exp (-(N : ℝ)) := by
    intro N
    let X : ProperPointedMeasured := Quot.out x.val
    have hx : toProperGHP X=x.val := Quot.out_eq _
    change localGHPDistance x.val (toProperGHP (X.closedBall (N : ℝ≥0)).toProper) ≤ _
    rw [←hx,ProperZero.properGHP_representative_inf_eq]
    exact (ProperTruncation.localGHP_ball_truncation_proved X (N : ℝ≥0)).1
  apply (tendsto_iff_dist_tendsto_zero).mpr
  have ht : Tendsto (fun N : ℕ => Real.exp (-(N : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  exact squeeze_zero (fun _ => dist_nonneg) (fun N => by simpa only [dist_comm] using hb N) ht

/-- Finite-law DCT on the original hyperbolic-class sigma. No topology or
standard-Borel assertion about this subtype is an extra hypothesis. -/
theorem integral_integerTruncation_tendsto (C : QuotientClassicalGeometry)
    (μ : Measure (HyperbolicClass C)) [IsFiniteMeasure μ] (f : ProperGHP →ᵇ ℝ) :
    Tendsto (fun N : ℕ => ∫ x, f (integerTruncation C N x) ∂μ) atTop
      (𝓝 (∫ x, f x.val ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro N
    exact (f.continuous.measurable.comp (measurable_integerTruncation C N)).aestronglyMeasurable
  · exact integrable_const ‖f‖
  · intro N
    exact ae_of_all μ (fun x => f.norm_coe_le_norm (integerTruncation C N x))
  · exact ae_of_all μ (fun x => f.continuous.continuousAt.tendsto.comp (integerTruncation_tendsto C x))

end WP.V5.Local.HyperbolicLaw
