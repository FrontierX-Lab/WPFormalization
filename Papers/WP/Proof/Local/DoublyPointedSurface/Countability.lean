import Papers.WP.Proof.Geometry.CompactProperContinuity.Functor
import Papers.WP.Proof.Local.DoublyPointedSurface.CompactCountability
import Papers.WP.Proof.Geometry.ProperMeasuredTruncation.Truncation
import Papers.WP.Proof.Local.Targets.MeasuredQuotients

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set MeasureTheory Filter Metric TopologicalSpace
open scoped Topology NNReal
namespace WP.V5.Local.DoubleSurface
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactProper
open WP.V5.Local.Statements

/-- The actual compact classes are dense in ALL original proper classes,
including nonlength spaces, zero measures and off-support roots. -/
theorem denseRange_compactToProperClass : DenseRange compactToProperClass := by
  let _ : MetricSpace ProperGHP := CompactGlobal.properClassMetric
  rw [Metric.denseRange_iff]
  intro x ε hε
  obtain ⟨X,rfl⟩ := Quot.exists_rep x
  have ht : Tendsto (fun N : ℕ => Real.exp (-(N : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N,hN⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
  refine ⟨toCompactGHP (X.closedBall (N : ℝ≥0)),?_⟩
  change localGHPDistance (toProperGHP X) (toProperGHP (X.closedBall (N : ℝ≥0)).toProper)<ε
  rw [ProperZero.properGHP_representative_inf_eq]
  exact (ProperTruncation.localGHP_ball_truncation_proved X (N : ℝ≥0)).1.trans_lt hN

/-- Second countability follows from the countable finite compact codes
and the continuous dense inclusion into the original proper class space. -/
theorem properGHP_secondCountable : SecondCountableTopology ProperGHP := by
  let _ : MetricSpace ProperGHP := CompactGlobal.properClassMetric
  let _ : SeparableSpace CompactGHP := compactGHP_separable_proved
  let _ : SeparableSpace ProperGHP := denseRange_compactToProperClass.separableSpace
    CompactGlobal.continuous_compactToProperClass
  infer_instance

theorem hyperbolicClass_countablySeparated (C : QuotientClassicalGeometry) :
    MeasurableSpace.CountablySeparated (HyperbolicClass C) := by
  let _ : MetricSpace ProperGHP := CompactGlobal.properClassMetric
  let _ := properGHP_secondCountable
  change MeasurableSpace.CountablySeparated {x : ProperGHP // ∃ Γ, quotientClass C Γ=x}
  infer_instance

end WP.V5.Local.DoubleSurface
