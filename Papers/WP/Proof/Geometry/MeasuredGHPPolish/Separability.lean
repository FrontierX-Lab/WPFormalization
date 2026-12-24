import Papers.WP.Proof.Geometry.MeasuredGHPPolish.FiniteModels
import Papers.WP.Proof.Geometry.CompactProperContinuity.Functor
import Papers.WP.Proof.Geometry.ProperMeasuredTruncation.Truncation

/-! Dense compact truncations transfer separability to the actual local
GHP topology, including its length-space subspace. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter TopologicalSpace
open scoped Topology NNReal

namespace WP.V5.MeasuredGeometry.PolishConstruction

open CompactProper CompactGlobal

private theorem compactToProper_dense : DenseRange compactToProperClass := by
  let : MetricSpace ProperGHP := properClassMetric
  apply Metric.denseRange_iff.mpr
  intro x ε hε
  obtain ⟨X, rfl⟩ := Quot.exists_rep x
  have hLarge : ∀ᶠ r : ℝ in atTop, Real.exp (-r) < ε :=
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually (Iio_mem_nhds hε)
  obtain ⟨r, hr, he⟩ := ((eventually_gt_atTop (0 : ℝ)).and hLarge).exists
  let R : ℝ≥0 := ⟨r, hr.le⟩
  refine ⟨toCompactGHP (X.closedBall R), ?_⟩
  change localGHPDistance (toProperGHP X) (compactToProperClass (toCompactGHP (X.closedBall R))) < ε
  rw [compactToProperClass_mk]
  have hRep : localGHPDistance (toProperGHP X) (toProperGHP (X.closedBall R).toProper) =
      localGHP X (X.closedBall R).toProper :=
    ProperZero.properGHP_representative_inf_eq X (X.closedBall R).toProper
  rw [hRep]
  exact (ProperTruncation.localGHP_ball_truncation_proved X R).1.trans_lt he

/-- The original ball-generated proper GHP topology is second countable. -/
theorem properGHP_secondCountable : SecondCountableTopology ProperGHP := by
  let : MetricSpace ProperGHP := properClassMetric
  let : SeparableSpace CompactGHP := compactGHP_separable
  let : SeparableSpace ProperGHP :=
    compactToProper_dense.separableSpace continuous_compactToProperClass
  infer_instance

/-- The original approximate-midpoint subspace is separable in the
restricted local GHP topology. -/
theorem properLengthGHP_separable : SeparableSpace ProperLengthGHP := by
  let : SecondCountableTopology ProperGHP := properGHP_secondCountable
  infer_instance

end WP.V5.MeasuredGeometry.PolishConstruction
