import Papers.WP.Proof.Analysis.Painleve.CCH.ActualFrobeniusBasis
import Mathlib.Analysis.Analytic.Order

/-! Common realization: the unchanged actual period has the normalized local Frobenius expansion. -/
noncomputable section
namespace WP.Analysis.PainleveActualFrobenius
open Complex Set Filter Metric PainleveNativeSmallCircle PainleveNativePeriodBasis
open PainleveNativeLowerContour
open scoped Topology

def actualFrobeniusA : ℂ := -12 / 5

def actualFrobeniusB : ℂ := -3 / 8 - (Real.log 24 : ℂ) / 2 + (Real.pi : ℂ) / 4 * I

def actualFrobeniusFreeCoefficient (s : ℂ) : ℂ :=
  actualFrobeniusF0 s * deriv nativeLowerContourPeriod s -
    deriv actualFrobeniusF0 s * nativeLowerContourPeriod s

def actualFrobeniusBase : ℂ := (actualFrobeniusRadius / 2 : ℝ) * I

def actualFrobeniusFreeValue : ℂ := actualFrobeniusFreeCoefficient actualFrobeniusBase

lemma actualFrobeniusBase_mem : actualFrobeniusBase ∈ actualFrobeniusDomain := by
  have hr := actualFrobeniusRadius_pos
  constructor
  · simpa [actualFrobeniusBase] using half_pos hr
  · simpa [actualFrobeniusBase, norm_mul, abs_of_pos hr] using half_lt_self hr

lemma actualFrobeniusDomain_convex : Convex ℝ actualFrobeniusDomain := by
  have hh : Convex ℝ {s : ℂ | 0 < s.im} :=
    (convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm
  have hb : Convex ℝ {s : ℂ | ‖s‖ < actualFrobeniusRadius} := by
    simpa only [ball, dist_zero_right] using convex_ball (0 : ℂ) actualFrobeniusRadius
  exact hh.inter hb

lemma actualFrobeniusFreeCoefficient_hasDerivAt {s : ℂ} (hs : s ∈ actualFrobeniusDomain) :
    HasDerivAt actualFrobeniusFreeCoefficient 0 s := by
  have h0 := actualFrobeniusF0_analytic s hs
  have hJ := nativeLowerContourPeriod_analytic s (actualFrobenius_upper hs)
  have hh := (h0.differentiableAt.hasDerivAt.mul hJ.deriv.differentiableAt.hasDerivAt).sub
    (h0.deriv.differentiableAt.hasDerivAt.mul hJ.differentiableAt.hasDerivAt)
  convert hh using 1
  · rfl
  · have hp := nativeLowerContourPeriod_picard_fuchs_explicit (actualFrobenius_upper hs)
    have hq := actualFrobeniusF0_pf hs
    linear_combination -actualFrobeniusF0 s * hp + nativeLowerContourPeriod s * hq

lemma actualFrobeniusFreeCoefficient_constant {s : ℂ} (hs : s ∈ actualFrobeniusDomain) :
    actualFrobeniusFreeCoefficient s = actualFrobeniusFreeValue := by
  apply actualFrobeniusDomain_open.is_const_of_deriv_eq_zero
    actualFrobeniusDomain_convex.isPreconnected
    (fun _ hz => by
      exact (actualFrobeniusFreeCoefficient_hasDerivAt hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (actualFrobeniusFreeCoefficient_hasDerivAt hz).deriv) hs actualFrobeniusBase_mem

lemma actualFrobeniusF1_deriv {s : ℂ} (hs : s ∈ smallCircleDomain) :
    deriv actualFrobeniusF1 s = deriv nativeSmallCirclePeriod s / frobeniusScale :=
  ((nativeSmallCirclePeriod_analytic s hs).differentiableAt.hasDerivAt.div_const
    frobeniusScale).deriv

lemma actual_J_F1_Wronskian {s : ℂ} (hs : s ∈ actualFrobeniusDomain) :
    nativeLowerContourPeriod s * deriv actualFrobeniusF1 s -
      deriv nativeLowerContourPeriod s * actualFrobeniusF1 s = -24 / 5 := by
  have hh := actualPeriodWronskian_value (actualFrobenius_upper hs)
  unfold actualPeriodWronskian at hh
  rw [actualFrobeniusF1_deriv (actualFrobenius_upper hs).2]
  unfold actualFrobeniusF1
  have he : (-24 * (Real.pi : ℂ) * I / 5) = (-24 / 5) * frobeniusScale := by
    unfold frobeniusScale
    ring
  rw [he] at hh
  field_simp [frobeniusScale_ne_zero] at hh ⊢
  linear_combination hh

lemma actual_J_reduction_representation {s : ℂ} (hs : s ∈ actualFrobeniusDomain) :
    nativeLowerContourPeriod s =
      (-24 / 5) * actualFrobeniusF0 s + actualFrobeniusFreeValue * actualFrobeniusF1 s := by
  have hW := actualFrobeniusWronskian_one hs
  have ha := actual_J_F1_Wronskian hs
  have hb := actualFrobeniusFreeCoefficient_constant hs
  unfold actualFrobeniusFreeCoefficient at hb
  linear_combination -nativeLowerContourPeriod s * hW + actualFrobeniusF0 s * ha +
    actualFrobeniusF1 s * hb

lemma actualFrobenius_imaginary_mem_eventually :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (t : ℂ) * I ∈ actualFrobeniusDomain := by
  filter_upwards [Ioo_mem_nhdsGT actualFrobeniusRadius_pos] with t ht
  constructor
  · simpa using ht.1
  · simpa [norm_mul, abs_of_pos ht.1] using ht.2

lemma actualFrobeniusP_slope_imaginary_limit :
    Tendsto (fun t : ℝ => (actualFrobeniusP ((t : ℂ) * I) - 1) / ((t : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (-5 / 96 : ℂ)) := by
  have ha := actualFrobeniusP_analytic 0 (mem_ball_self actualFrobeniusRadius_pos)
  have hh := ha.differentiableAt.hasDerivAt.tendsto_slope
  have he : Tendsto (fun t : ℝ => (t : ℂ) * I) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨nativeImaginaryEnergy_tendsto_zero, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') I_ne_zero
  simpa only [Function.comp_def, slope_def_field, sub_zero, actualFrobeniusP_zero,
    actualFrobeniusP_deriv_zero] using hh.comp he

lemma actualSmallFactor_clog_correction_limit :
    Tendsto (fun t : ℝ => (actualSmallFactor ((t : ℂ) * I) - 1) * log ((t : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  have hd : ContinuousAt (dslope actualSmallFactor 0) 0 :=
    continuousAt_dslope_same.mpr
      (actualSmallFactor_analytic 0 smallCircleDomain_zero).differentiableAt
  have hh := imaginary_mul_clog_zero_limit.mul
    (hd.tendsto.comp nativeImaginaryEnergy_tendsto_zero)
  simp only [zero_mul] at hh
  exact hh.congr (fun t => by
    dsimp only [Function.comp_def]
    have he := sub_smul_dslope actualSmallFactor (0 : ℂ) ((t : ℂ) * I)
    simp only [sub_zero, smul_eq_mul, actualSmallFactor_zero] at he
    rw [← he]
    ring)

lemma actualFrobeniusF0_finite_part_limit :
    Tendsto (fun t : ℝ => (actualFrobeniusF0 ((t : ℂ) * I) - 1 +
      (5 / 48) * ((t : ℂ) * I) * log ((t : ℂ) * I)) / ((t : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (-5 / 96 : ℂ)) := by
  have hh := actualFrobeniusP_slope_imaginary_limit.sub
    (actualSmallFactor_clog_correction_limit.const_mul (5 / 48 : ℂ))
  simp only [mul_zero, sub_zero] at hh
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  exact hh.congr' (hpos.mono fun t ht => by
    dsimp only
    unfold actualFrobeniusF0
    rw [actualFrobeniusF1_eq]
    field_simp [Complex.ofReal_ne_zero.mpr ht.ne', I_ne_zero]
    ring)

lemma actualFrobeniusFreeValue_value : actualFrobeniusFreeValue = 2 * actualFrobeniusB := by
  have hk := (actualSmallFactor_analytic 0 smallCircleDomain_zero).continuousAt.tendsto.comp
    nativeImaginaryEnergy_tendsto_zero
  rw [actualSmallFactor_zero] at hk
  have hh := (actualFrobeniusF0_finite_part_limit.const_mul (-24 / 5 : ℂ)).add
    (hk.const_mul actualFrobeniusFreeValue)
  have heq : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (-24 / 5 : ℂ) * ((actualFrobeniusF0 ((t : ℂ) * I) - 1 +
        (5 / 48) * ((t : ℂ) * I) * log ((t : ℂ) * I)) / ((t : ℂ) * I)) +
        actualFrobeniusFreeValue * actualSmallFactor ((t : ℂ) * I) =
      (nativeLowerContourPeriod ((t : ℂ) * I) + 24 / 5 -
        ((t : ℂ) * I / 2) * log ((t : ℂ) * I)) / ((t : ℂ) * I) := by
    filter_upwards [actualFrobenius_imaginary_mem_eventually] with t ht
    rw [actual_J_reduction_representation ht, actualFrobeniusF1_eq]
    have hn : (t : ℂ) ≠ 0 := by
      intro hz
      exact (actualFrobenius_nonzero ht) (by rw [hz, zero_mul])
    field_simp [hn, I_ne_zero]
    ring
  have he := tendsto_nhds_unique (hh.congr' heq) actualPeriod_imaginary_finite_part
  unfold actualPeriodFiniteCoefficient at he
  unfold actualFrobeniusB
  linear_combination he

/-- The same actual integral period has the normalized local Frobenius representation. -/
theorem actualPeriod_frobenius_normal_form {s : ℂ} (hs : s ∈ actualFrobeniusDomain) :
    nativeLowerContourPeriod s = 2 * actualFrobeniusA * actualFrobeniusF0 s +
      2 * actualFrobeniusB * actualFrobeniusF1 s := by
  rw [actual_J_reduction_representation hs, actualFrobeniusFreeValue_value]
  unfold actualFrobeniusA
  ring

def actualHolomorphicPeriodPart (s : ℂ) : ℂ :=
  2 * actualFrobeniusA * actualFrobeniusP s + 2 * actualFrobeniusB * actualFrobeniusF1 s

def actualHolomorphicPeriodResidual : ℂ → ℂ := dslope (dslope actualHolomorphicPeriodPart 0) 0

lemma actualHolomorphicPeriodPart_analytic :
    AnalyticOnNhd ℂ actualHolomorphicPeriodPart (ball (0 : ℂ) actualFrobeniusRadius) := by
  intro s hs
  exact (analyticAt_const.mul (actualFrobeniusP_analytic s hs)).add
    (analyticAt_const.mul (actualFrobeniusF1_analytic s (actualFrobenius_mem hs)))

lemma actualHolomorphicPeriodPart_zero : actualHolomorphicPeriodPart 0 = -24 / 5 := by
  simp [actualHolomorphicPeriodPart, actualFrobeniusP_zero, actualFrobeniusF1_zero,
    actualFrobeniusA]
  ring

lemma actualHolomorphicPeriodPart_deriv_zero :
    deriv actualHolomorphicPeriodPart 0 = actualPeriodFiniteCoefficient := by
  have ha := actualFrobeniusP_analytic 0 (mem_ball_self actualFrobeniusRadius_pos)
  have hp := ha.differentiableAt.hasDerivAt
  have hk := (actualFrobeniusF1_analytic 0 smallCircleDomain_zero).differentiableAt.hasDerivAt
  have hh := (hp.const_mul (2 * actualFrobeniusA)).add (hk.const_mul (2 * actualFrobeniusB))
  have hH : HasDerivAt actualHolomorphicPeriodPart actualPeriodFiniteCoefficient 0 := by
    convert hh using 1
    · rfl
    · rw [actualFrobeniusP_deriv_zero, actualFrobeniusF1_deriv_zero]
      unfold actualPeriodFiniteCoefficient actualFrobeniusA actualFrobeniusB
      ring
  exact hH.deriv

lemma actualPeriod_holomorphic_log_decomposition {s : ℂ} (hs : s ∈ actualFrobeniusDomain) :
    nativeLowerContourPeriod s =
      actualHolomorphicPeriodPart s + actualFrobeniusF1 s / 2 * log s := by
  rw [actualPeriod_frobenius_normal_form hs]
  unfold actualHolomorphicPeriodPart actualFrobeniusF0 actualFrobeniusA
  ring

lemma actualHolomorphicPeriodResidual_analytic :
    AnalyticOnNhd ℂ actualHolomorphicPeriodResidual (ball (0 : ℂ) actualFrobeniusRadius) := by
  have hb : ball (0 : ℂ) actualFrobeniusRadius ∈ 𝓝 (0 : ℂ) :=
    ball_mem_nhds 0 actualFrobeniusRadius_pos
  have hd := (Complex.differentiableOn_dslope hb).mpr
    actualHolomorphicPeriodPart_analytic.differentiableOn
  exact ((Complex.differentiableOn_dslope hb).mpr hd).analyticOnNhd isOpen_ball

lemma actualHolomorphicPeriodResidual_identity (s : ℂ) :
    s ^ 2 * actualHolomorphicPeriodResidual s =
      actualHolomorphicPeriodPart s + 24 / 5 - actualPeriodFiniteCoefficient * s := by
  have h1 := sub_smul_dslope actualHolomorphicPeriodPart (0 : ℂ) s
  have h2 := sub_smul_dslope (dslope actualHolomorphicPeriodPart 0) (0 : ℂ) s
  simp only [sub_zero, smul_eq_mul, dslope_same, actualHolomorphicPeriodPart_zero,
    actualHolomorphicPeriodPart_deriv_zero] at h1 h2
  unfold actualHolomorphicPeriodResidual
  linear_combination s * h2 + h1

lemma actualPeriod_full_log_remainder {s : ℂ} (hs : s ∈ actualFrobeniusDomain) :
    nativeLowerContourPeriod s + 24 / 5 - actualPeriodFiniteCoefficient * s -
      actualFrobeniusF1 s / 2 * log s = s ^ 2 * actualHolomorphicPeriodResidual s := by
  rw [actualPeriod_holomorphic_log_decomposition hs, actualHolomorphicPeriodResidual_identity]
  ring

lemma actualPeriod_leading_log_remainder {s : ℂ} (hs : s ∈ actualFrobeniusDomain) :
    nativeLowerContourPeriod s + 24 / 5 - s / 2 * log s - actualPeriodFiniteCoefficient * s =
      s ^ 2 * (actualHolomorphicPeriodResidual s +
        (1 / 2) * dslope actualSmallFactor 0 s * log s) := by
  have hH := actualHolomorphicPeriodResidual_identity s
  have hk := sub_smul_dslope actualSmallFactor (0 : ℂ) s
  simp only [sub_zero, smul_eq_mul, actualSmallFactor_zero] at hk
  rw [actualPeriod_holomorphic_log_decomposition hs, actualFrobeniusF1_eq]
  linear_combination -hH - (s * log s / 2) * hk

/-- Actual local bounds: the full actual K log term has a pure quadratic remainder. -/
theorem actualPeriod_frobenius_remainder_bounds :
    ∃ δ M : ℝ, 0 < δ ∧ δ ≤ actualFrobeniusRadius ∧ 0 < M ∧
      ∀ s : ℂ, 0 < s.im → ‖s‖ < δ →
        ‖nativeLowerContourPeriod s + 24 / 5 - actualPeriodFiniteCoefficient * s -
          actualFrobeniusF1 s / 2 * log s‖ ≤ M * ‖s‖ ^ 2 ∧
        ‖nativeLowerContourPeriod s + 24 / 5 - s / 2 * log s -
          actualPeriodFiniteCoefficient * s‖ ≤ M * ‖s‖ ^ 2 * (1 + ‖log s‖) := by
  let D := ‖actualHolomorphicPeriodResidual 0‖ + 1
  let E := ‖dslope actualSmallFactor 0 0‖ + 1
  have hR := (actualHolomorphicPeriodResidual_analytic 0
    (mem_ball_self actualFrobeniusRadius_pos)).continuousAt.norm.tendsto
  have hK := (continuousAt_dslope_same.mpr
    (actualSmallFactor_analytic 0 smallCircleDomain_zero).differentiableAt).norm.tendsto
  have hD : ∀ᶠ s in 𝓝 (0 : ℂ), ‖actualHolomorphicPeriodResidual s‖ < D :=
    hR.eventually (Iio_mem_nhds (lt_add_one _))
  have hE : ∀ᶠ s in 𝓝 (0 : ℂ), ‖dslope actualSmallFactor 0 s‖ < E :=
    hK.eventually (Iio_mem_nhds (lt_add_one _))
  obtain ⟨d, hd, hbound⟩ := Metric.eventually_nhds_iff.mp (hD.and hE)
  refine ⟨min d actualFrobeniusRadius, D + E,
    lt_min hd actualFrobeniusRadius_pos, min_le_right _ _, ?_, ?_⟩
  · dsimp [D, E]
    positivity
  intro s hi hs
  have hsd : ‖s‖ < d := lt_of_lt_of_le hs (min_le_left _ _)
  obtain ⟨hRs, hEs⟩ := hbound (by simpa only [dist_zero_right] using hsd)
  have hmem : s ∈ actualFrobeniusDomain := ⟨hi, lt_of_lt_of_le hs (min_le_right _ _)⟩
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hEpos : 0 < E := by dsimp [E]; positivity
  constructor
  · rw [actualPeriod_full_log_remainder hmem, norm_mul, norm_pow]
    nlinarith [sq_nonneg ‖s‖, mul_nonneg (sq_nonneg ‖s‖) hEpos.le]
  · rw [actualPeriod_leading_log_remainder hmem, norm_mul, norm_pow]
    have hh : ‖actualHolomorphicPeriodResidual s +
        (1 / 2 : ℂ) * dslope actualSmallFactor 0 s * log s‖ ≤
        (D + E) * (1 + ‖log s‖) := by
      calc
        _ ≤ ‖actualHolomorphicPeriodResidual s‖ +
            ‖(1 / 2 : ℂ) * dslope actualSmallFactor 0 s * log s‖ := norm_add_le _ _
        _ ≤ D + (1 / 2) * E * ‖log s‖ := by
          simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
          gcongr
        _ ≤ _ := by nlinarith [norm_nonneg (log s)]
    calc
      _ ≤ ‖s‖ ^ 2 * ((D + E) * (1 + ‖log s‖)) :=
        mul_le_mul_of_nonneg_left hh (sq_nonneg _)
      _ = _ := by ring

end WP.Analysis.PainleveActualFrobenius

