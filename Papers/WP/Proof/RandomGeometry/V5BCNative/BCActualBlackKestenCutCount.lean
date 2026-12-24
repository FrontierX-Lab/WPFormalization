import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualBlackKestenPhysicalDurations
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualStationaryHalfCutFrequency
import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedStartTail.SourceTail

/-! The original black Kesten root grid marks all literal half cuts. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common RootCone SourceTail FixedCutProduct FirstHalfFactor FixedStartTail StationaryPath
open WP.Probability.SpineClassicalProposal

private theorem leftShift_iterate_eq_shiftBy (m : ℕ) (ω : Trajectory) :
    leftShift^[m] ω = shiftBy m ω := by
  induction m generalizing ω with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    funext j
    change ω ((j + 1) + m) = ω (j + (m + 1))
    congr 1
    omega

open Classical in
private theorem stationaryLiteralHalfCutIndicator_eq (ω : Trajectory) (j : ℕ) :
    stationaryLiteralHalfCutIndicator (shiftBy j ω) =
      if (ω j, ω (j + 1)) ∈ literalHalfCutPair then 1 else 0 := by
  unfold stationaryLiteralHalfCutIndicator
  rw [indicator_apply]
  simp only [mem_preimage, shiftBy, Nat.zero_add, Nat.one_add]

private theorem earliestCut_birkhoffSum (ω : Trajectory) (h : ℕ)
    (hω : ω ∈ earliestCutEvent h) :
    birkhoffSum leftShift stationaryLiteralHalfCutIndicator (h + 1) ω = 1 := by
  have hNo : NoEarlierCut h (takePrefix (h + 1) ω) := hω.1
  have hCut : (ω h, ω (h + 1)) ∈ literalHalfCutPair := hω.2
  have hZero : birkhoffSum leftShift stationaryLiteralHalfCutIndicator h ω = 0 := by
    unfold birkhoffSum
    refine Finset.sum_eq_zero fun j hj => ?_
    have hBefore : (ω j, ω (j + 1)) ∉ literalHalfCutPair :=
      hNo j (Finset.mem_range.mp hj)
    rw [leftShift_iterate_eq_shiftBy, stationaryLiteralHalfCutIndicator_eq,
      ite_eq_right hBefore]
  rw [birkhoffSum_succ_apply, hZero, leftShift_iterate_eq_shiftBy,
    stationaryLiteralHalfCutIndicator_eq, ite_eq_left hCut, zero_add]

private theorem source_ae_originalBlackKestenPrefix_cuts
    (S : SourceFamily) :
    ∀ᵐ ω ∂sourceTrajectoryLaw halfType (S halfType), ∀ n : ℕ,
      (originalBlackKestenPrefixReadout n ω).2 ∈ ⋃ h, earliestCutEvent h := by
  let ν := sourceTrajectoryLaw halfType (S halfType)
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr
      (S halfType).isProbability
  rw [ae_all_iff]
  intro n
  let _ := originalBlackKestenPrefixMeasure_probability n
  have hMap : ν.map (fun ω => (originalBlackKestenPrefixReadout n ω).2) = ν := by
    change ν.map (Prod.snd ∘ originalBlackKestenPrefixReadout n) = _
    rw [← Measure.map_map measurable_snd (measurable_originalBlackKestenPrefixReadout n),
      sourceTrajectoryLaw_map_originalBlackKestenPrefixReadout S n, Measure.map_snd_prod]
    simp [ν]
  exact ae_of_ae_map (measurable_originalBlackKestenPrefixReadout n).snd.aemeasurable
    (hMap.symm ▸ source_ae_earliestCutEvent halfType (S halfType))

private def elapsed (ω : Trajectory) (n : ℕ) : ℕ :=
  originalBlackKestenPrefixPhysicalLength n (originalBlackKestenPrefixReadout n ω).1

private theorem prefixReadout_tail_succ (n : ℕ) (ω : Trajectory) :
    (originalBlackKestenPrefixReadout (n + 1) ω).2 =
      (originalBlackKestenPrefixReadout n (originalBlackKestenStep ω).2).2 := rfl

private theorem earliestCut_count_elapsed (n : ℕ) (ω : Trajectory)
    (hω : ∀ i : ℕ, (originalBlackKestenPrefixReadout i ω).2 ∈ ⋃ h, earliestCutEvent h) :
    n ≤ elapsed ω n ∧
      birkhoffSum leftShift stationaryLiteralHalfCutIndicator (elapsed ω n) ω = (n : ℝ) := by
  induction n generalizing ω with
  | zero => simp [elapsed, originalBlackKestenPrefixPhysicalLength]
  | succ n ih =>
    let ω' := (originalBlackKestenStep ω).2
    have hω' (j : ℕ) : (originalBlackKestenPrefixReadout j ω').2 ∈ ⋃ h, earliestCutEvent h := by
      rw [← prefixReadout_tail_succ]
      exact hω (j + 1)
    obtain ⟨h, hh⟩ := mem_iUnion.mp (hω 0)
    have hh' : ω ∈ earliestCutEvent h := hh
    have ⟨hL, hTail⟩ := originalBlackKestenStep_physicalDuration ω h hh'
    have hElapsed : elapsed ω (n + 1) = h + 1 + elapsed ω' n := by
      change actualBlackMutantPhysicalEdgeLength (originalBlackKestenStep ω).1.1 + elapsed ω' n = _
      rw [hL]
    have h' := ih ω' hω'
    refine ⟨by rw [hElapsed]; omega, ?_⟩
    rw [hElapsed, birkhoffSum_add_right_apply, earliestCut_birkhoffSum ω h hh',
      leftShift_iterate_eq_shiftBy, ← hTail, h'.2, Nat.cast_add, Nat.cast_one, add_comm]

private theorem elapsed_eq_sum_durations (n : ℕ) (ω : Trajectory) :
    (elapsed ω n : ℝ) = ∑ j ∈ Finset.range n, originalBlackKestenPhysicalDuration ω j := by
  induction n generalizing ω with
  | zero => simp [elapsed, originalBlackKestenPrefixPhysicalLength]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    change ((actualBlackMutantPhysicalEdgeLength (originalBlackKestenStep ω).1.1 +
      elapsed (originalBlackKestenStep ω).2 n : ℕ) : ℝ) =
      (∑ j ∈ Finset.range n, originalBlackKestenPhysicalDuration (originalBlackKestenStep ω).2 j) +
        (actualBlackMutantPhysicalEdgeLength (originalBlackKestenStep ω).1.1 : ℝ)
    rw [Nat.cast_add, ih, add_comm]

private theorem fullFrequency_of_tailFrequency (ω : Trajectory) (c : ℝ)
    (h : Tendsto (fun n : ℕ => birkhoffAverage ℝ leftShift
      stationaryLiteralHalfCutIndicator n (leftShift ω)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => birkhoffAverage ℝ leftShift
      stationaryLiteralHalfCutIndicator n ω) atTop (𝓝 c) := by
  have hDiff : Tendsto (fun n : ℕ => birkhoffAverage ℝ leftShift
      stationaryLiteralHalfCutIndicator n (leftShift ω) -
        birkhoffAverage ℝ leftShift stationaryLiteralHalfCutIndicator n ω) atTop (𝓝 0) := by
    simp only [birkhoffAverage_apply_sub_birkhoffAverage, smul_eq_mul]
    apply squeeze_zero_norm' (a := fun n : ℕ => (n : ℝ)⁻¹) _ tendsto_inv_atTop_nhds_zero_nat
    apply Eventually.of_forall
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    refine mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg n)) ?_
    rw [leftShift_iterate_eq_shiftBy, stationaryLiteralHalfCutIndicator_eq]
    have hZero := stationaryLiteralHalfCutIndicator_eq ω 0
    have he : shiftBy 0 ω = ω := rfl
    rw [he] at hZero
    rw [hZero]
    split_ifs <;> norm_num
  convert h.sub hDiff using 1
  · funext n
    ring
  · ring_nf

/-- The ergodic half-cut frequency holds for each original fixed-angle
source as well, through its actual post-first raw trajectory. -/
theorem original_source_literalHalfCut_frequency (θ : SpineType) (T : ClassicalSpineSource θ) :
    ∀ᵐ ω ∂sourceTrajectoryLaw θ T, Tendsto
      (fun n : ℕ => birkhoffAverage ℝ leftShift stationaryLiteralHalfCutIndicator n ω)
      atTop (𝓝 ((J0 (WP.firstJ₀Zero / 2)) ^ 2 / |Real.cos WP.firstJ₀Zero|)) := by
  have hMap : (sourceTrajectoryLaw θ T).map leftShift = postFirstRawLaw θ := by
    rw [sourceTrajectoryLaw, Measure.map_map measurable_leftShift_trajectory measurable_subtype_coe]
    exact actual_source_first_tail θ T
  have h := (actual_post_first_path_absolutelyContinuous θ).ae_le
    actual_stationary_literalHalfCut_frequency
  have h' := ae_of_ae_map (μ := sourceTrajectoryLaw θ T)
    measurable_leftShift_trajectory.aemeasurable (hMap.symm ▸ h)
  exact h'.mono fun ω hω => fullFrequency_of_tailFrequency ω _ hω


/-- The mean physical length of an actual original black Kesten block is
exactly the reciprocal of the stationary angular cut rate. -/
theorem actualBlackMutantPhysicalLengthMean_eq_bessel (S : SourceFamily) :
    actualBlackMutantPhysicalLengthMean =
      |Real.cos WP.firstJ₀Zero| / (J0 (WP.firstJ₀Zero / 2)) ^ 2 := by
  let c := (J0 (WP.firstJ₀Zero / 2)) ^ 2 / |Real.cos WP.firstJ₀Zero|
  have hFreq := original_source_literalHalfCut_frequency halfType (S halfType)
  have hMean := originalBlackKestenPhysicalDuration_strongLaw (S halfType)
  have hCuts := source_ae_originalBlackKestenPrefix_cuts S
  let _ : IsProbabilityMeasure (sourceTrajectoryLaw halfType (S halfType)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr
      (S halfType).isProbability
  obtain ⟨ω, hωF, hωM, hωC⟩ := (hFreq.and (hMean.and hCuts)).exists
  have hCount (n : ℕ) := earliestCut_count_elapsed n ω hωC
  have hAtTop : Tendsto (elapsed ω) atTop atTop :=
    tendsto_atTop_mono (fun n => (hCount n).1) tendsto_id
  have hLimit : Tendsto (fun n : ℕ =>
      birkhoffAverage ℝ leftShift stationaryLiteralHalfCutIndicator (elapsed ω n) ω *
        ((elapsed ω n : ℝ) / (n : ℝ))) atTop (𝓝 (c * actualBlackMutantPhysicalLengthMean)) := by
    simp_rw [elapsed_eq_sum_durations]
    exact (hωF.comp hAtTop).mul hωM
  have hOne : Tendsto (fun n : ℕ =>
      birkhoffAverage ℝ leftShift stationaryLiteralHalfCutIndicator (elapsed ω n) ω *
        ((elapsed ω n : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hel : (elapsed ω n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (hn.trans_le (hCount n).1).ne'
    rw [birkhoffAverage, (hCount n).2, smul_eq_mul]
    field_simp
  have h : c * actualBlackMutantPhysicalLengthMean = 1 := tendsto_nhds_unique hLimit hOne
  have hc : c ≠ 0 := by
    intro hc
    simp [hc] at h
  calc
    actualBlackMutantPhysicalLengthMean = c⁻¹ := by
      apply (mul_left_cancel₀ hc)
      rw [h, mul_inv_cancel₀ hc]
    _ = _ := inv_div ..

end WP.V5.Brownian.BC.OrdinaryOffspring
