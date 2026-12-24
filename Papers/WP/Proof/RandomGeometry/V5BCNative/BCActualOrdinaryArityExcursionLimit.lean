import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualArityBridgeRootedExcursionLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedBridgeReadout

/-! The ordinary marked tree arity path converges to the original radial
excursion at its actual arity scale, with the original endpoint conditioning. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set WP.V5.Brownian.TangentCoding
open scoped ENNReal Topology BoundedContinuousFunction

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open WP.V5.Brownian.MeasuredReroot

private abbrev Path := C(Icc (0 : ℝ) 1, ℝ)

/-- The original radial excursion at the original arity standard-deviation scale. -/
def actualArityRadialExcursionProbability : ProbabilityMeasure Path :=
  normalizedExcursionRadialBridgeLaw.map (fun e => arityScale • originalNormalizedRadialUnitPath e)

theorem actualArityBridgeCandidateRooted_eq_radialExcursion :
    (((actualMarkedBridgeWienerLaw 0).map actualArityBridgeAttachMinimum).map
      (Function.uncurry actualArityBridgeCircularRotation) : ProbabilityMeasure Path) =
        actualArityRadialExcursionProbability := by
  apply ProbabilityMeasure.toMeasure_injective
  have hAttach := measurable_actualArityBridgeAttachMinimum
  have hRotate := continuous_actualArityBridgeCircularRotation.measurable
  simp only [ProbabilityMeasure.toMeasure_map, actualArityRadialExcursionProbability]
  rw [Measure.map_map hRotate hAttach]
  exact actual_minimumRootedArityBridge_excursion_path_law

/-- Under exact joint length and leaf conditioning on the genuine ordinary
tree word, the arity path converges to the original scaled excursion. -/
theorem originalOrdinaryMarkedListArity_radialExcursion_integral_limit
    (leaves : ℕ → ℕ) (d : ℝ)
    (hz : Tendsto (fun n => actualMarkedBridgeScaledEndpoint n (-1, (leaves n : ℤ))) atTop
      (𝓝 (0, d))) (f : Path →ᵇ ℝ) :
    Tendsto (fun n =>
      ((((actualMarkedWordProbability n) {x | actualMarkedWordSum x =
        (-1, (leaves n : ℤ))})⁻¹ * n : ℝ≥0∞).toReal) *
        ∫ w, f (originalOrdinaryMarkedListArity n w) ∂originalOrdinaryMarkedWordLaw.restrict
          {w | w.length = n ∧ (w.map Prod.snd).sum = leaves n})
      atTop (𝓝 (∫ x, f x ∂(actualArityRadialExcursionProbability : Measure Path))) := by
  rw [← actualArityBridgeCandidateRooted_eq_radialExcursion]
  exact originalOrdinaryMarkedListArity_integral_limit leaves d hz f

end WP.V5.Brownian.BC.OrdinaryOffspring
