import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualPoissonAdapter.StrictMinorization
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualPoissonAdapter.RowMean
import Papers.WP.Proof.Probability.V5SpineClassical.Poisson

/-! OWN applicability of the exact approved generic Poisson principle.
All actual m/kernel/moment/minorization/variance inputs are genuinely proved.
The ordinary input is isolated in V5SpineClassical.Poisson. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.ActualPoissonAdapter
open Common TerminalDictionary SpineKernel StationaryLabelPair StationaryConditionalMean
open StationaryNoncoboundary
open WP.Probability.SpineClassicalProposal

/-- The explicit generic principle is separated from actual applicability. -/
theorem actual_corrector_from_generic (prior : DoeblinPoissonTarget) :
    ∃ ε : ℝ, 0<ε ∧ ε<1 ∧
      (∀ θ : SpineType, ENNReal.ofReal ε • actualStationaryMeasure≤actualSpineKernel θ) ∧
      ∃ g : SpineType → ℝ, Measurable g ∧ MemLp g 2 actualStationaryMeasure ∧
        (∫ θ, g θ ∂actualStationaryMeasure)=0 ∧
        (∀ᵐ θ ∂actualStationaryMeasure,
          g θ-(∫ a, g a ∂actualSpineKernel θ)=conditionalMean θ) ∧
        eLpNorm g 2 actualStationaryMeasure≤ENNReal.ofReal (1/ε)*eLpNorm conditionalMean 2 actualStationaryMeasure ∧
        (∀ᵐ θ ∂actualStationaryMeasure,
          Integrable (fun s => correctedIncrement g (θ,s)) (actualStepKernel θ) ∧
          (∫ s, correctedIncrement g (θ,s) ∂actualStepKernel θ)=0) ∧
        MemLp (correctedIncrement g) 2 parentStepLaw ∧
        (0 < ∫ p, (correctedIncrement g p)^2 ∂parentStepLaw) := by
  let : StandardBorelSpace SpineType := measurableSet_Ico.standardBorel
  obtain ⟨ε,hε,hε1,hminor⟩ := actual_strict_angle_minorization
  obtain ⟨g,hg,hg2,hg0,hP,hbound⟩ := prior actualStationaryMeasure actualSpineKernel
    actualSpineKernel_invariant ε hε hε1 hminor conditionalMean
    conditionalMean_stronglyMeasurable.measurable actual_conditionalMean_centered_L2.1
    actual_conditionalMean_centered_L2.2
  exact ⟨ε,hε,hε1,hminor,g,hg,hg2,hg0,hP,hbound,
    actual_poisson_corrected_row_zero g hg hg2 hP,
    actual_corrected_increment_memLp_two g hg hg2,actual_corrected_second_moment_pos g hg hg2⟩

/-- Actual Poisson corrector with true zero row mean, finite L2 and positive variance. -/
theorem actual_corrector_exists :
    ∃ ε : ℝ, 0<ε ∧ ε<1 ∧
      (∀ θ : SpineType, ENNReal.ofReal ε • actualStationaryMeasure≤actualSpineKernel θ) ∧
      ∃ g : SpineType → ℝ, Measurable g ∧ MemLp g 2 actualStationaryMeasure ∧
        (∫ θ, g θ ∂actualStationaryMeasure)=0 ∧
        (∀ᵐ θ ∂actualStationaryMeasure,
          g θ-(∫ a, g a ∂actualSpineKernel θ)=conditionalMean θ) ∧
        eLpNorm g 2 actualStationaryMeasure≤ENNReal.ofReal (1/ε)*eLpNorm conditionalMean 2 actualStationaryMeasure ∧
        (∀ᵐ θ ∂actualStationaryMeasure,
          Integrable (fun s => correctedIncrement g (θ,s)) (actualStepKernel θ) ∧
          (∫ s, correctedIncrement g (θ,s) ∂actualStepKernel θ)=0) ∧
        MemLp (correctedIncrement g) 2 parentStepLaw ∧
        (0 < ∫ p, (correctedIncrement g p)^2 ∂parentStepLaw) :=
  actual_corrector_from_generic WP.Probability.SpineClassical.classical_doeblin_poisson

end WP.V5.Brownian.BC.ActualPoissonAdapter
