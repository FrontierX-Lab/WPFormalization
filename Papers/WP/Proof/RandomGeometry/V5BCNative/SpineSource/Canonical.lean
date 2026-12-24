import Papers.WP.Proof.RandomGeometry.V5BCNative.RootCone.SourceCone

/-! The actual BC path measure is determined by all its original cylinders. -/

noncomputable section

namespace WP.V5.Brownian.BC.Common

open MeasureTheory RootCone SourceConstruction

/-- The constructed full marked BC trajectory law, packaged with its actual
finite cylinders. -/
def canonicalSpineSource (θ : SpineType) : ClassicalSpineSource θ :=
  ⟨strictLaw θ, inferInstance, strictLaw_cylinders θ⟩

/-- Agreement of the finite original cylinders forces equality of the full
strict spine laws, including the complete marked side trees. -/
theorem classicalSpineSource_probability_eq_strictLaw (θ : SpineType)
    (S : ClassicalSpineSource θ) : S.probability = strictLaw θ := by
  change S.probability = (canonicalSpineSource θ).probability
  have hEmb : MeasurableEmbedding (Subtype.val : Spine θ.val → Trajectory) :=
    MeasurableEmbedding.subtype_coe (measurableSet_validTrajectory θ.val)
  apply hEmb.map_injective
  change sourceTrajectoryLaw θ S = sourceTrajectoryLaw θ (canonicalSpineSource θ)
  let _ : IsProbabilityMeasure (sourceTrajectoryLaw θ S) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr S.isProbability
  exact trajectory_measure_ext _ _ (fun h _ =>
    (sourceTrajectoryLaw_cylinders θ S h).trans
      (sourceTrajectoryLaw_cylinders θ (canonicalSpineSource θ) h).symm)

end WP.V5.Brownian.BC.Common
