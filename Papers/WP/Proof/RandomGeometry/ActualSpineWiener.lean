import Papers.WP.Proof.RandomGeometry.V5BCNative.OriginalSourceFCLT.Wiener
import Papers.WP.Proof.RandomGeometry.V5BCNative.OriginalSourceFCLT.IntegerScales

/-! The integer-indexed spine limit at the stationary scale for all starting angles. -/

namespace WP.V5.Brownian.BC.OriginalSourceFCLT

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal
open Common SourceConstruction SpineKernel StationaryPath StationaryRawAdapter
open StationaryCorrectedFCLT StationaryBracket
open WP.Probability WP.Probability.SpineClassicalProposal WP.Probability.Wiener

/-- All starts share the stationary variance, on the literal integer grid and Wiener law. -/
theorem joint_spine_integer_wiener :
    ∃ g : SpineType → ℝ, Measurable g ∧ MemLp g 2 actualStationaryMeasure ∧
      0 < varianceScale g ∧ (varianceScale g)^2 = stationaryVariance g ∧
        ∀ θ : SpineType,
          (∀ (h : ℕ) (ω : Spine θ.val) (t : Time),
            (sourceLabelPath h ω.val).val t =
              trajectoryLabel ω.val ⌊(h : ℝ) * t.val⌋₊ / Real.sqrt (h : ℝ)) ∧
          LawConverges (fun _ : ℕ => strictLaw θ) (fun h ω => sourceLabelPath h ω.val)
            standardWienerPathLaw.toMeasure (scaledUnitWienerPath (varianceScale g)) := by
  obtain ⟨g, hg, hL2, hσ, hlimit⟩ := actual_source_raw_fclt_all_fixed_starts
  refine ⟨g, hg, hL2, hσ, actual_varianceScale_sq g hg hL2, fun θ => ?_⟩
  refine ⟨fun h ω t => sourceLabelPath_val h ω.val t, ?_⟩
  let S : ClassicalSpineSource θ := ⟨strictLaw θ, inferInstance, strictLaw_cylinders θ⟩
  have h := hlimit θ S (C(ℝ≥0, ℝ)) standardWienerPathLaw.toMeasure (fun t ω => ω t)
    coordinate_isBrownian_standardWienerPathLaw (scaledUnitWienerPath (varianceScale g))
    (measurable_scaledUnitWienerPath _).aemeasurable (ae_of_all _ fun _ _ => rfl)
  intro F
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [sourceLabelPath_succ] using h F

end WP.V5.Brownian.BC.OriginalSourceFCLT
