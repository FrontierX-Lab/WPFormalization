import Papers.WP.Proof.Spectral.Cheeger.RelaxedCheegerCenteredMass
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRelaxedCoarea
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicMedian
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSlopeMeasurable

/-! A length bound for the two-sided superlevel areas supplies the sharp
centered L¹ slope inequality through the original metric coarea bound. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter MeasureTheory Set WP.Analysis.MetricRelaxation WP.Analysis.RelaxedCheeger
open scoped ENNReal NNReal Topology

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X]

omit [MetricSpace X] [BorelSpace X] [ProperSpace X] [SecondCountableTopology X] in
/-- The median deviation is bounded by the integral of the smaller level
area. Pointwise, the interval of thresholds between a value and the median
has length equal to their absolute difference. -/
private theorem median_deviation_le_level_area
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f)
    (hf₀ : ∀ x, 0 ≤ f x) {c : ℝ} (hc₀ : 0 ≤ c)
    (hcMinus : μ {x | f x < c} ≤ μ univ / 2) (hcPlus : μ {x | c < f x} ≤ μ univ / 2) :
    (∫⁻ x, ‖f x - c‖ₑ ∂μ) ≤
      ∫⁻ t in Ioi (0 : ℝ), min (μ {x | t < f x}) (μ {x | t < f x}ᶜ) := by
  let B : Set (ℝ × X) := {p | p.1 ∈ Ioo (f p.2) c ∪ Ioo c (f p.2)}
  let k := B.indicator (fun _ => (1 : ℝ≥0∞))
  have hB : MeasurableSet B := by
    exact ((measurableSet_lt (hf.comp measurable_snd) measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)).union
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst (hf.comp measurable_snd)))
  have hK : Measurable k := measurable_const.indicator hB
  have hinner (x : X) : (∫⁻ t in Ioi (0 : ℝ), k (t, x)) = ‖f x - c‖ₑ := by
    let J := Ioo (f x) c ∪ Ioo c (f x)
    have hJ : MeasurableSet J := measurableSet_Ioo.union measurableSet_Ioo
    have hsub : J ⊆ Ioi (0 : ℝ) := by
      rintro t (ht | ht)
      · exact (hf₀ x).trans_lt ht.1
      · exact hc₀.trans_lt ht.1
    change (∫⁻ t in Ioi (0 : ℝ), J.indicator (1 : ℝ → ℝ≥0∞) t) = _
    rw [lintegral_indicator_one hJ, Measure.restrict_apply hJ, inter_eq_left.mpr hsub,
      Real.enorm_eq_ofReal_abs]
    rcases le_total (f x) c with h | h
    · rw [show J = Ioo (f x) c from union_eq_left.mpr
        (by rw [Ioo_eq_empty (not_lt.mpr h)]; exact empty_subset _), Real.volume_Ioo,
        abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    · rw [show J = Ioo c (f x) from union_eq_right.mpr
        (by rw [Ioo_eq_empty (not_lt.mpr h)]; exact empty_subset _), Real.volume_Ioo,
        abs_of_nonneg (sub_nonneg.mpr h)]
  simp_rw [← hinner]
  change (∫⁻ x, ∫⁻ t in Ioi (0 : ℝ), k (t, x) ∂volume ∂μ) ≤ _
  rw [← lintegral_lintegral_swap (f := fun t x => k (t, x)) hK.aemeasurable]
  apply lintegral_mono
  intro t
  let D := {x | t < f x}
  let A := {x | t ∈ Ioo (f x) c ∪ Ioo c (f x)}
  have hD : MeasurableSet D := measurableSet_lt measurable_const hf
  have hA : MeasurableSet A := hB.preimage (measurable_const.prodMk measurable_id)
  change (∫⁻ x, A.indicator (1 : X → ℝ≥0∞) x ∂μ) ≤ min (μ D) (μ Dᶜ)
  rw [lintegral_indicator_one hA]
  rcases lt_trichotomy t c with ht | rfl | ht
  · have hhalf : μ Dᶜ ≤ μ univ / 2 :=
      (measure_mono (show Dᶜ ⊆ {x | f x < c} from fun x hx => (not_lt.mp (show ¬ t < f x from hx)).trans_lt ht)).trans hcMinus
    have hsmall := measure_le_compl_of_le_half μ hD.compl hhalf
    rw [compl_compl] at hsmall
    have h : A ⊆ Dᶜ := by
      rintro x (hx | hx)
      · exact not_lt.mpr hx.1.le
      · exact False.elim (ht.not_gt hx.1)
    exact le_min ((measure_mono h).trans hsmall) (measure_mono h)
  · have hempty : A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x (hx | hx)
      · exact (lt_irrefl t) hx.2
      · exact (lt_irrefl t) hx.1
    simp [hempty]
  · have hhalf : μ D ≤ μ univ / 2 :=
      (measure_mono (show D ⊆ {x | c < f x} from fun _ hx => ht.trans hx)).trans hcPlus
    have hsmall := measure_le_compl_of_le_half μ hD hhalf
    have h : A ⊆ D := by
      rintro x (hx | hx)
      · exact False.elim (ht.not_gt hx.2)
      · exact hx.2
    exact le_min (measure_mono h) ((measure_mono h).trans hsmall)

/-- A nonnegative Lipschitz test with the two-sided perimeter estimate on
almost every positive level satisfies the centered L¹ slope inequality. -/
theorem centeredL1Mass_bound_of_perimeter_coarea
    (μ : Measure X) [IsFiniteMeasure μ] (x₀ : X)
    {f : X → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (hf₀ : ∀ x, 0 ≤ f x)
    {h : ℝ≥0∞} (hh : h ≠ ⊤)
    (hcut : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      let D := {x | t < f x}
      h * min (μ D) (μ Dᶜ) ≤ perimeter μ D
        (measurableSet_lt measurable_const hf.continuous.measurable) (measure_ne_top μ _)) :
    h * centeredL1Mass μ f ≤ ∫⁻ x, localSlope f x ∂μ := by
  obtain ⟨a, haMinus, haPlus⟩ := measurable_exists_finite_measure_median μ hf.continuous.measurable
  let c := max a 0
  have hc₀ : 0 ≤ c := le_max_right _ _
  have hcMinus : μ {x | f x < c} ≤ μ univ / 2 := by
    by_cases ha : a ≤ 0
    · have hset : {x | f x < c} = ∅ := by
        ext x
        simp [c, max_eq_right ha, not_lt.mpr (hf₀ x)]
      rw [hset, measure_empty]
      exact bot_le
    · simpa [c, max_eq_left (le_of_not_ge ha)] using haMinus
  have hcPlus : μ {x | c < f x} ≤ μ univ / 2 :=
    (measure_mono (show {x | c < f x} ⊆ {x | a < f x} from fun x hx =>
      show a < f x from (show a ≤ c from le_max_left _ _).trans_lt hx)).trans haPlus
  have harea := median_deviation_le_level_area μ hf.continuous.measurable hf₀ hc₀ hcMinus hcPlus
  have hmeas := measurable_localSlope_of_continuous f hf.continuous
  calc
    _ ≤ h * (∫⁻ x, ‖f x - c‖ₑ ∂μ) := mul_le_mul_of_nonneg_left (iInf_le _ c) bot_le
    _ ≤ h * (∫⁻ t in Ioi (0 : ℝ), min (μ {x | t < f x}) (μ {x | t < f x}ᶜ)) :=
      mul_le_mul_of_nonneg_left harea bot_le
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), perimeter μ {x | t < f x}
        (measurableSet_lt measurable_const hf.continuous.measurable) (measure_ne_top μ _) := by
      rw [← lintegral_const_mul' _ _ hh]
      exact lintegral_mono_ae hcut
    _ ≤ ∫⁻ x, localSlope f x ∂μ :=
      relaxed_perimeter_coarea_le_lipschitz μ x₀ f hf hmeas (Eventually.of_forall fun _ => le_rfl)

end WP.Spectral.RelativeGeodesic
