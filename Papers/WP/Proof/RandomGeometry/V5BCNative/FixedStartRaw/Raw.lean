import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedStartRaw.RawShift
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryRawFCLT.J1Stability
import Papers.WP.Proof.Probability.V5SpineClassical.J1Opens

/-! Actual raw-label FCLT on EVERY fixed Source first-tail, with one common
variance. Stationarity of the fixed-start shift is NOT assumed; its genuine
raw maximum bound removes that shift. Original initial finite term is separate. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace WP.V5.Brownian.BC.FixedStartRaw
open Common SpineKernel StationaryPath StationaryMartingale StationaryMaximum
open StationaryRawAdapter StationaryRawFCLT StationaryCorrectedFCLT FixedStartWhitt FixedStartTail
open WP.Probability WP.Probability.SpineClassicalProposal WP.Probability.SpineStepPath

lemma actual_post_first_raw_law_of_corrected (θ : SpineType) (g : SpineType → ℝ)
    (hg : Measurable g) (hL2 : MemLp g 2 actualStationaryMeasure)
    {ΩB : Type*} [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
    (Z : ΩB → Path) (hZ : AEMeasurable Z νB)
    (hcorrected : LawConverges (fun _ : ℕ => postFirstRawLaw θ)
      (fun n => stepPath (pathIncrement g) n) νB Z) :
    LawConverges (fun _ : ℕ => postFirstRawLaw θ) rawLabelPath νB Z := by
  let : OpensMeasurableSpace Path := WP.Probability.SpineClassical.classical_j1_opensMeasurable
  have hshift (n : ℕ) : Measurable (fun ω => rawLabelPath n (leftShift ω)) :=
    (measurable_rawLabelPath n).comp measurable_leftShift_trajectory
  have herr := actual_post_first_uniform_coboundary θ g hg hL2 1 (by norm_num)
  have hshifted := j1_lawConverges_of_expected_error_of_opens
    WP.Probability.SpineClassical.classical_j1_literal_metric
    (fun _ : ℕ => postFirstRawLaw θ)
    (fun n => stepPath (pathIncrement g) n) (fun n ω => rawLabelPath n (leftShift ω)) νB Z
    (fun n => (actual_corrected_path_measurable g hg n).aemeasurable)
    (fun n => (hshift n).aemeasurable) hZ (fun n => uniformCoboundary g n 1)
    herr.1 (fun n ω => uniformCoboundary_nonneg g n 1 ω) (actual_j1_distance_error g)
    herr.2 hcorrected
  have hraw := actual_post_first_raw_shift_error θ
  exact j1_lawConverges_of_expected_error_of_opens
    WP.Probability.SpineClassical.classical_j1_literal_metric
    (fun _ : ℕ => postFirstRawLaw θ) (fun n ω => rawLabelPath n (leftShift ω)) rawLabelPath νB Z
    (fun n => (hshift n).aemeasurable) (fun n => (measurable_rawLabelPath n).aemeasurable) hZ
    rawShiftError hraw.1 rawShiftError_nonneg actual_raw_shift_j1_error hraw.2 hshifted

theorem actual_all_fixed_post_raw_fclt :
    ∃ g : SpineType → ℝ, Measurable g ∧ MemLp g 2 actualStationaryMeasure ∧ 0 < varianceScale g ∧
      ∀ (θ : SpineType) (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (B : ℝ≥0 → ΩB → ℝ), IsBrownianReal B νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB, ∀ t : Time,
            (Z ω).val t=varianceScale g*B ⟨t.val,t.property.1⟩ ω) →
          LawConverges (fun _ : ℕ => postFirstRawLaw θ) rawLabelPath νB Z := by
  obtain ⟨g,hg,hL2,hσ,hCLT⟩ := actual_all_fixed_post_corrected_fclt
  refine ⟨g,hg,hL2,hσ,?_⟩
  intro θ ΩB _ νB _ B hB Z hZ hrepr
  exact actual_post_first_raw_law_of_corrected θ g hg hL2 νB Z hZ
    (hCLT θ ΩB νB B hB Z hZ hrepr)

end WP.V5.Brownian.BC.FixedStartRaw
