import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualStationaryHalfCutMass
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryPath.AdjacentPairs
import Vendor.Birkhoff.Pointwise

/-! The actual full-state stationary spine has the exact long-run literal
half-cut frequency. The cut reads the continuation angle and the next
actual split in the same original trajectory. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC

open Common StationaryPath StationaryFullStep StationaryLabelPair StationaryNoncoboundary
open WP.V5.Brownian.TerminalDictionary WP.V5.Brownian.SpineKernel
open WP.Probability.SpineClassicalProposal

/-- The actual cut over two consecutive full spine states. -/
def literalHalfCutPair : Set (SpineStep × SpineStep) :=
  {p | continuationType p.1 ≤ Real.pi / 2 ∧
    Real.pi / 2 ≤ finiteType p.2 + continuationType p.2}

private theorem measurable_finiteType_add_continuationType :
    Measurable (fun s : SpineStep => finiteType s + continuationType s) :=
  (measurable_snd.fst.fst : Measurable finiteType).add measurable_snd.fst.snd

private theorem measurableSet_literalHalfCutPair : MeasurableSet literalHalfCutPair :=
  (measurableSet_le ((measurable_snd.fst.snd : Measurable continuationType).comp
    measurable_fst) measurable_const).inter
      (measurableSet_le measurable_const
        (measurable_finiteType_add_continuationType.comp measurable_snd))

private theorem stationaryStepLaw_ae_continuation_valid :
    ∀ᵐ s ∂stationaryStepLaw, continuationType s ∈ Ico 0 Real.pi := by
  apply ae_iff.mpr
  unfold stationaryStepLaw
  have hM : MeasurableSet {s : SpineStep | continuationType s ∉ Ico 0 Real.pi} :=
    ((measurable_snd.fst.snd : Measurable continuationType) measurableSet_Ico).compl
  rw [Measure.bind_apply hM actualStepKernel.aemeasurable]
  have h θ : actualStepKernel θ {s | continuationType s ∉ Ico 0 Real.pi} = 0 :=
    ae_iff.mp (step_continuation_ae_valid θ)
  simp only [h, lintegral_zero]

set_option maxHeartbeats 600000 in
-- Elaborate the typed kernels and the adjacent law on full spine steps.
/-- The stationary adjacent-pair law on the full spine is the original
actual incoming-angle and next-split cut law. -/
theorem actual_stationaryAdjacentLaw_literalHalfCutPair :
    stationaryAdjacentLaw literalHalfCutPair =
      ENNReal.ofReal ((J0 (WP.firstJ₀Zero / 2)) ^ 2 / |Real.cos WP.firstJ₀Zero|) := by
  let L : Set SpineType := {θ | θ.val ≤ Real.pi / 2}
  let A : Set SpineStep := {s | Real.pi / 2 ≤ finiteType s + continuationType s}
  have hL : MeasurableSet L := measurableSet_le measurable_subtype_coe measurable_const
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const measurable_finiteType_add_continuationType
  let F : SpineType → ℝ≥0∞ := fun θ => L.indicator (fun φ => actualStepKernel φ A) θ
  have hF : Measurable F :=
    ((Measure.measurable_coe hA).comp actualStepKernel.measurable).indicator hL
  let _ := stationaryStepLaw_probability
  rw [stationaryAdjacentLaw, Measure.compProd_apply measurableSet_literalHalfCutPair]
  have hFormula : (∫⁻ s, fullStepKernel s (Prod.mk s ⁻¹' literalHalfCutPair) ∂stationaryStepLaw) =
      ∫⁻ s, F (nextAngle s) ∂stationaryStepLaw := by
    apply lintegral_congr_ae
    filter_upwards [stationaryStepLaw_ae_continuation_valid] with s hs
    have hNext : (nextAngle s).val = continuationType s := by
      rw [nextAngle, validAngle_of_valid _ hs]
    rw [fullStepKernel_apply]
    by_cases h : nextAngle s ∈ L
    · have h' : continuationType s ≤ Real.pi / 2 := by simpa only [L, mem_ofPred_eq, hNext] using h
      have hPre : Prod.mk s ⁻¹' literalHalfCutPair = A := by
        ext t
        simp [literalHalfCutPair, A, h']
      rw [hPre]
      simp only [F, indicator_of_mem h]
    · have h' : ¬continuationType s ≤ Real.pi / 2 := by simpa only [L, mem_ofPred_eq, hNext] using h
      have hPre : Prod.mk s ⁻¹' literalHalfCutPair = ∅ := by
        ext t
        simp [literalHalfCutPair, h']
      rw [hPre, measure_empty]
      simp only [F, indicator_of_notMem h]
  rw [hFormula, ← lintegral_map hF measurable_nextAngle, stationary_step_nextAngle_map]
  change (∫⁻ θ, L.indicator (fun φ => actualStepKernel φ A) θ ∂actualStationaryMeasure) = _
  rw [lintegral_indicator hL]
  exact actualStationaryLiteralHalfCutMass_eq

/-- Indicator of the literal cut at the initial pair of the original raw
stationary trajectory. -/
def stationaryLiteralHalfCutIndicator (ω : Trajectory) : ℝ :=
  ((fun u : Trajectory => (u 0, u 1)) ⁻¹' literalHalfCutPair).indicator (fun _ => 1) ω

private theorem stationaryLiteralHalfCutIndicator_integral :
    (∫ ω, stationaryLiteralHalfCutIndicator ω ∂stationaryRawLaw) =
      (J0 (WP.firstJ₀Zero / 2)) ^ 2 / |Real.cos WP.firstJ₀Zero| := by
  let E : Set Trajectory := (fun u : Trajectory => (u 0, u 1)) ⁻¹' literalHalfCutPair
  have hPair : Measurable (fun u : Trajectory => (u 0, u 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hE : MeasurableSet E := measurableSet_literalHalfCutPair.preimage hPair
  change (∫ ω, E.indicator (fun _ => (1 : ℝ)) ω ∂stationaryRawLaw) = _
  rw [integral_indicator hE, integral_const, measureReal_def,
    Measure.restrict_apply_univ, smul_eq_mul, mul_one]
  change (stationaryRawLaw ((fun u : Trajectory => (u 0, u 1)) ⁻¹' literalHalfCutPair)).toReal = _
  rw [← Measure.map_apply hPair measurableSet_literalHalfCutPair,
    actual_stationary_adjacent_pair 0, actual_stationaryAdjacentLaw_literalHalfCutPair,
    ENNReal.toReal_ofReal (by positivity)]

set_option maxHeartbeats 600000 in
-- Resolve the stationary trajectory and vendor ergodic instances.
/-- The actual stationary spine's empirical literal cut frequency
converges almost surely to the paper's Bessel cut rate. -/
theorem actual_stationary_literalHalfCut_frequency :
    ∀ᵐ ω ∂stationaryRawLaw, Tendsto
      (fun n : ℕ => birkhoffAverage ℝ leftShift stationaryLiteralHalfCutIndicator n ω)
      atTop (𝓝 ((J0 (WP.firstJ₀Zero / 2)) ^ 2 / |Real.cos WP.firstJ₀Zero|)) := by
  have hPair : Measurable (fun u : Trajectory => (u 0, u 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hInt : Integrable stationaryLiteralHalfCutIndicator stationaryRawLaw :=
    integrable_const (1 : ℝ) |>.indicator (measurableSet_literalHalfCutPair.preimage hPair)
  rw [← stationaryLiteralHalfCutIndicator_integral]
  exact WP.Probability.BirkhoffVendor.tendsto_birkhoffAverage_ae_integral
    actual_stationary_raw_ergodic hInt

end WP.V5.Brownian.BC
