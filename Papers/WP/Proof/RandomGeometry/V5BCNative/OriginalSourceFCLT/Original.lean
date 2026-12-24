import Papers.WP.Proof.RandomGeometry.V5BCNative.OriginalSourceFCLT.SourceComparison
import Papers.WP.Proof.Probability.V5TruncatedDistanceStability.WeakStability

/-! The ORIGINAL unshifted raw Source38 spine-label FCLT, for EVERY fixed
initial type including0, with ONE common positive stationary variance. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace WP.V5.Brownian.BC.OriginalSourceFCLT
open Common SpineKernel StationaryPath StationaryMaximum StationaryRawAdapter
open StationaryCorrectedFCLT FixedStartTail FixedStartRaw
open WP.Probability WP.Probability.SpineClassicalProposal

/-- All actual source-specific martingale, variance, bracket, jump, fixed-start
and initial-term obligations are supplied. Only normal genuine Brownian motion
and its measurable original Path realization remain explicit. -/
theorem actual_source_raw_fclt_all_fixed_starts :
    ∃ g : SpineType → ℝ, Measurable g ∧ MemLp g 2 actualStationaryMeasure ∧ 0 < varianceScale g ∧
      ∀ (θ : SpineType) (S : ClassicalSpineSource θ)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (B : ℝ≥0 → ΩB → ℝ), IsBrownianReal B νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB, ∀ t : Time,
            (Z ω).val t=varianceScale g*B ⟨t.val,t.property.1⟩ ω) →
          LawConverges (fun _ : ℕ => S.probability) (fun n ω => rawLabelPath n ω.val) νB Z := by
  obtain ⟨g,hg,hL2,hσ,hCLT⟩ := actual_all_fixed_post_raw_fclt
  refine ⟨g,hg,hL2,hσ,?_⟩
  intro θ S ΩB _ νB _ B hB Z hZ hrepr
  obtain ⟨m,hm,hmt⟩ := WP.Probability.SpineClassical.classical_j1_literal_metric
  let : MetricSpace Path := m.replaceTopology hmt.symm
  let : OpensMeasurableSpace Path := WP.Probability.SpineClassical.classical_j1_opensMeasurable
  have hd (x y : Path) : edist x y=j1EDist x y := congrFun (congrFun hm x) y
  have hS : Measurable (fun ω : Spine θ.val => leftShift ω.val) :=
    measurable_leftShift_trajectory.comp measurable_subtype_coe
  have hX (n : ℕ) : Measurable (fun ω : Spine θ.val => rawLabelPath n (leftShift ω.val)) :=
    (measurable_rawLabelPath n).comp hS
  have hY (n : ℕ) : Measurable (fun ω : Spine θ.val => rawLabelPath n ω.val) :=
    (measurable_rawLabelPath n).comp measurable_subtype_coe
  have hshiftlaw : LawConverges (fun _ : ℕ => S.probability)
      (fun n ω => rawLabelPath n (leftShift ω.val)) νB Z := by
    intro F
    have hbase := hCLT θ ΩB νB B hB Z hZ hrepr F
    have he (n : ℕ) : (∫ ω : Spine θ.val, F (rawLabelPath n (leftShift ω.val)) ∂S.probability)=
        ∫ ω, F (rawLabelPath n ω) ∂postFirstRawLaw θ := by
      have hmF : Measurable (fun ω : Trajectory => F (rawLabelPath n ω)) :=
        F.continuous.measurable.comp (measurable_rawLabelPath n)
      calc
        _ = ∫ ω, F (rawLabelPath n ω) ∂S.probability.map (fun ω => leftShift ω.val) :=
          (integral_map hS.aemeasurable hmF.aestronglyMeasurable).symm
        _ = _ := by rw [actual_source_first_tail]
    simpa only [←he] using hbase
  have herror := actual_source_truncated_shift_mean θ S
  have hbound (n : ℕ) (ω : Spine θ.val) :
      min 1 (dist (rawLabelPath n (leftShift ω.val)) (rawLabelPath n ω.val)) ≤
        sourceTruncatedShiftError n ω.val := by
    let a : ℝ := |rawIncrement 0 ω.val|/Real.sqrt ((n+1 : ℕ) : ℝ)
    let b : ℝ := scaledMaxJump rawIncrement n 1 (leftShift ω.val)
    have ha : 0 ≤ a := div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    have hb : 0 ≤ b := actual_raw_maximum_nonneg n 1 (leftShift ω.val)
    have hh : dist (rawLabelPath n (leftShift ω.val)) (rawLabelPath n ω.val) ≤ a+b := by
      apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg ha hb)).mp
      rw [←edist_dist,hd]
      exact actual_source_j1_shift n ω.val
    exact (min_le_min_left 1 hh).trans (min_one_add_bound a b hb)
  exact TruncatedDistanceStability.lawConverges_of_expected_truncated_distance_of_opens
    (fun _ : ℕ => S.probability)
    (fun n ω => rawLabelPath n (leftShift ω.val)) (fun n ω => rawLabelPath n ω.val) νB Z
    (fun n => (hX n).aemeasurable) (fun n => (hY n).aemeasurable) hZ
    (fun n ω => sourceTruncatedShiftError n ω.val) herror.1 hbound herror.2 hshiftlaw

/-- The source-facing common scale, without exposing a Poisson corrector as
an extra premise. Positive finite variance is sigma^2, a real number. -/
theorem actual_source_raw_fclt_common_scale :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (θ : SpineType) (S : ClassicalSpineSource θ)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (B : ℝ≥0 → ΩB → ℝ), IsBrownianReal B νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) →
          LawConverges (fun _ : ℕ => S.probability) (fun n ω => rawLabelPath n ω.val) νB Z := by
  obtain ⟨g,_hg,_hL2,hσ,hCLT⟩ := actual_source_raw_fclt_all_fixed_starts
  exact ⟨varianceScale g,hσ,hCLT⟩

end WP.V5.Brownian.BC.OriginalSourceFCLT
