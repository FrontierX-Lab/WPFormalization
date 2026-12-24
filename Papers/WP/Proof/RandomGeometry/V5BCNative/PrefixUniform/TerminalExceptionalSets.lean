import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixTV.RNCap
import Papers.WP.Proof.RandomGeometry.V5BrownianLikelihood

/-! The entire coefficient tail at the original terminal angle in Appendix Y. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.NativePrefixUniform
open Common CompactCoefficient WP.V5.Brownian.SpineKernel WP.V5.BrownianPrefix
open ProbabilityTheory WP.V5.Brownian.TerminalDictionary

private theorem normalized_tree_coefficient_on_type (θ : SpineType) :
    Tendsto (fun k => normalizedTreeCoefficient k θ.val) atTop (𝓝 1) :=
  (normalizedTreeCoefficient_tendstoUniformlyOn θ).tendsto_at ⟨θ.property.1, le_rfl⟩

/-- The original exceptional set, taking the supremum over all integer
remaining sizes at least ⌊N/2⌋. -/
def coefficientExceptionalSet (η : ℝ) (N : ℕ) : Set ℝ :=
  Ico 0 Real.pi ∩ tailBad normalizedTreeCoefficient η (N / 2)

theorem measurable_coefficientExceptionalSet (η : ℝ) (N : ℕ) :
    MeasurableSet (coefficientExceptionalSet η N) :=
  measurableSet_Ico.inter
    (tailBad_measurable _ measurable_normalizedTreeCoefficient η (N / 2))

private theorem coefficientExceptionalSet_antitone (η : ℝ) :
    Antitone (coefficientExceptionalSet η) := by
  intro N M h
  exact inter_subset_inter_right _ (tailBad_antitone _ η (Nat.div_le_div_right h))

private theorem coefficientExceptionalSet_iInter (η : ℝ) (hη : 0 < η) :
    (⋂ N, coefficientExceptionalSet η N) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro b hb
  have htype := (mem_iInter.mp hb 0).1
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (normalized_tree_coefficient_on_type ⟨b,htype⟩) η hη
  obtain ⟨k, hk, hbad⟩ := (mem_iInter.mp hb (2 * K)).2
  have hstart : K ≤ k := by
    have hdiv : 2 * K / 2 = K := by omega
    change 2 * K / 2 ≤ k at hk
    simpa only [hdiv] using hk
  have hgood := hK k hstart
  rw [Real.dist_eq] at hgood
  exact (not_lt_of_ge hgood.le) hbad

private theorem HTypeMeasure_finite : IsFiniteMeasure HTypeMeasure := by
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr Real.pi_pos.le) continuous_H.continuousOn
  constructor
  rw [← lintegral_one, HTypeMeasure_lintegral _ measurable_const]
  simp only [mul_one]
  calc
    _ ≤ ∫⁻ _ in Ico 0 Real.pi, ENNReal.ofReal (H b) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      exact ENNReal.ofReal_le_ofReal (hmax (Ico_subset_Icc_self hx))
    _ < ∞ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem stationary_coefficient_exception_probability (η : ℝ) (hη : 0 < η) :
    Tendsto (fun N => stationaryTypeMeasure (coefficientExceptionalSet η N)) atTop (𝓝 0) := by
  let : IsProbabilityMeasure stationaryTypeMeasure :=
    WP.V5.Brownian.StationaryAnalytic.spine_density_probabilities_proved.1
  have h := tendsto_measure_iInter_atTop (μ := stationaryTypeMeasure)
    (fun N => (measurable_coefficientExceptionalSet η N).nullMeasurableSet)
    (coefficientExceptionalSet_antitone η) ⟨0, measure_ne_top _ _⟩
  rw [coefficientExceptionalSet_iInter η hη, measure_empty] at h
  exact h

/-- Uniform in the positive depth and all incoming types, even when the
depth and the initial type vary with N. No independence from the omitted
mass is imposed on the actual terminal type. -/
theorem actual_terminal_coefficient_exception_probability (η : ℝ) (hη : 0 < η)
    (h : ℕ → ℕ) (θ : ℕ → SpineType) :
    Tendsto (fun N =>
      ((prefixMeasure (h N + 1) (θ N).val).map (prefixTerminal (θ N).val (h N + 1)))
        (coefficientExceptionalSet η N)) atTop (𝓝 0) := by
  let : IsFiniteMeasure HTypeMeasure := HTypeMeasure_finite
  obtain ⟨D, _, hD⟩ := prefix_terminal_uniform_domination
  have hlim : Tendsto (fun N => HTypeMeasure (coefficientExceptionalSet η N)) atTop (𝓝 0) := by
    have hC := tendsto_measure_iInter_atTop (μ := HTypeMeasure)
      (fun N => (measurable_coefficientExceptionalSet η N).nullMeasurableSet)
      (coefficientExceptionalSet_antitone η) ⟨0, measure_ne_top _ _⟩
    rw [coefficientExceptionalSet_iInter η hη, measure_empty] at hC
    exact hC
  have hm := ENNReal.Tendsto.const_mul hlim (a := ENNReal.ofReal D) (Or.inr ENNReal.ofReal_ne_top)
  simp only [mul_zero] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm (fun _ => zero_le) ?_
  intro N
  have hBound := Measure.le_iff.mp (hD (h N) (θ N)) _
    (measurable_coefficientExceptionalSet η N)
  simpa only [Measure.smul_apply, smul_eq_mul] using hBound

/-- The original exceptional probability also vanishes for bounded and zero
depths along any sequence with a fixed initial angle. -/
theorem actual_terminal_coefficient_exception_probability_all_depths (η : ℝ) (hη : 0 < η)
    (h : ℕ → ℕ) (θ : SpineType) :
    Tendsto (fun N => ((prefixMeasure (h N) θ.val).map (prefixTerminal θ.val (h N)))
      (coefficientExceptionalSet η N)) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (normalized_tree_coefficient_on_type θ) η hη
  have hpos := actual_terminal_coefficient_exception_probability η hη
    (fun N => h N - 1) (fun _ => θ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpos
    (Eventually.of_forall (fun _ => zero_le)) ?_
  filter_upwards [eventually_ge_atTop (2 * K)] with N hN
  rcases eq_or_ne (h N) 0 with hz | hz
  · have hnot : θ.val ∉ coefficientExceptionalSet η N := by
      rintro ⟨_, k, hk, hbad⟩
      have hdiv : K ≤ N / 2 := by omega
      have hgood := hK k (hdiv.trans hk)
      rw [Real.dist_eq] at hgood
      exact (not_lt_of_ge hgood.le) hbad
    rw [hz, actual_prefix_terminal_map θ 0, pow_zero]
    change ((Measure.dirac θ).map (Subtype.val : SpineType → ℝ))
      (coefficientExceptionalSet η N) ≤ _
    rw [Measure.map_dirac' measurable_subtype_coe,
      Measure.dirac_apply' _ (measurable_coefficientExceptionalSet η N)]
    simp [hnot]
  · rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hz)]

/-- The literal marked likelihood retains the original lower bound on the
small omitted-mass event outside the whole coefficient exceptional set. -/
theorem actual_prefix_likelihood_lower_off_exception (θ : SpineType) (η : ℝ)
    (hη : 0 < η) (hη1 : η < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ (h : ℕ) (p : PrefixData h),
      PrefixAdmissible θ.val h p → prefixMass h p ≤ N / 2 →
      prefixTerminal θ.val h p ∉ coefficientExceptionalSet η N →
      ENNReal.ofReal ((1 - η) / (1 + η)) ≤ min (prefixRNDensity θ.val N h p) 1 := by
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (normalized_tree_coefficient_on_type θ) η hη
  filter_upwards [eventually_ge_atTop (max 1 K)] with N hN
  intro h p hp hm hbad
  have hN0 : 0 < N := (le_max_left 1 K).trans hN
  have hroot := hK N ((le_max_right 1 K).trans hN)
  rw [Real.dist_eq] at hroot
  have hcoeff : normalizedTreeCoefficient N θ.val ≤ 1 + η := by
    linarith [(le_abs_self _).trans hroot.le]
  have hb := GrowingPrefixRN.prefix_admissible_terminal h θ.val p hp
  have hgood : remainingError θ.val N h p ≤ η := by
    apply le_of_not_gt
    intro hn
    exact hbad ⟨hb, N - prefixMass h p, by omega, hn⟩
  exact GrowingPrefixRN.prefixRN_cap_lower θ N h hN0 p hp (by omega) η hη hη1 hgood hcoeff

end WP.V5.Brownian.BC.NativePrefixUniform
