import Papers.WP.Proof.Local.SamplingBorel.Frame
import Papers.WP.Proof.Local.TupleIntegral.SamplingLaws

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
namespace WP.V5.Local.SamplingBorel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral

/-- The literal area/angle-rooted configuration law is a probability for
EVERY actual cofinite group. No parametric-family measurability is used. -/
theorem surfaceConfigurationLaw_isProbability (Gamma : CofiniteSurfaceGroup) (R : ℝ) :
    IsProbabilityMeasure (surfaceConfigurationLaw Gamma R) := by
  let := normalizedFrameMeasure_isProbability Gamma
  constructor
  rw [surfaceConfigurationLaw, Measure.map_apply (measurable_frameConfiguration Gamma.val R)
    MeasurableSet.univ, Set.preimage_univ, measure_univ]

end WP.V5.Local.SamplingBorel
