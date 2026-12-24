import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.Domains

/-! The full one-ended trajectory law, with the unnormalized Bessel weight. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.P0AuthorRebase

open Common Common.Followup RootCone SourceTail MeasureTheory ProbabilityTheory Set
open WP.V5.Brownian.TerminalDictionary
open scoped ENNReal

/-- The retraction supplies a measurable extension away from the legal initial types. -/
def infiniteLaw (θ : ℝ) : Measure Trajectory :=
  ENNReal.ofReal (H θ) • sourceTrajectoryLaw (validAngle θ)
    (canonicalSpineSource (validAngle θ))

theorem infiniteLaw_eq (θ : SpineType) (T : ClassicalSpineSource θ) :
    infiniteLaw θ.val = ENNReal.ofReal (H θ.val) • sourceTrajectoryLaw θ T := by
  unfold infiniteLaw
  rw [validAngle_of_valid θ.val θ.property]
  change ENNReal.ofReal (H θ.val) • sourceTrajectoryLaw θ (canonicalSpineSource θ) = _
  rw [sourceTrajectoryLaw, sourceTrajectoryLaw,
    classicalSpineSource_probability_eq_strictLaw θ T]
  rfl

@[fun_prop]
theorem measurable_infiniteLaw : Measurable infiniteLaw := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [infiniteLaw, Measure.smul_apply, smul_eq_mul]
  exact measurable_H.ennreal_ofReal.mul
    ((Measure.measurable_coe hA).comp
      ((measurable_sourceTrajectoryLaw canonicalSpineSource).comp measurable_validAngle))

theorem infiniteLaw_mass (θ : ℝ) : infiniteLaw θ univ = ENNReal.ofReal (H θ) := by
  have hp : IsProbabilityMeasure (sourceTrajectoryLaw (validAngle θ)
      (canonicalSpineSource (validAngle θ))) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr
      (canonicalSpineSource (validAngle θ)).isProbability
  rw [infiniteLaw, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]

instance infiniteLaw_finite (θ : ℝ) : IsFiniteMeasure (infiniteLaw θ) :=
  ⟨by rw [infiniteLaw_mass]; exact ENNReal.ofReal_lt_top⟩

end WP.V5.Brownian.BC.P0AuthorRebase
