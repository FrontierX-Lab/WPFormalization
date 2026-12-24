import Papers.WP.Proof.Analysis.Painleve.CCH.ActualPeriodFrobeniusNormalForm
import Papers.WP.Proof.Analysis.Painleve.CCH.ActualLocalSchwarzMap
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Quantitative error for the unchanged actual period quotient at zero.
The small-circle quadratic estimate is derived from its analytic factor;
no desired remainder or endpoint rate is an input. -/
noncomputable section
namespace WP.Analysis.PainleveEndpointRates
open Complex Set Filter Metric
open PainleveActualFrobenius PainleveNativeSmallCircle PainleveNativeLowerContour
open PainleveNote9FullDomain PainleveNativeNote9Graph PainleveOriginalSchwarz
open PainleveActualHat
open scoped Topology

/-- The literal coefficient appearing in the original (68). -/
def endpointSlope : ℂ := 5 * (Real.pi : ℂ) * I / 24

/-- An actual uniform quadratic bound, not merely a derivative limit on a ray. -/
theorem actualSmallCircle_quadratic_bound :
    ∃ δ A : ℝ, 0 < δ ∧ δ ≤ 1 / 6 ∧ 0 < A ∧
      ∀ s : ℂ, ‖s‖ < δ →
        ‖nativeSmallCirclePeriod s - (Real.pi : ℂ) * I * s‖ ≤ A * ‖s‖ ^ 2 := by
  let B := ‖dslope actualSmallFactor 0 0‖ + 1
  have hk := (continuousAt_dslope_same.mpr
    (actualSmallFactor_analytic 0 smallCircleDomain_zero).differentiableAt).norm.tendsto
  have he : ∀ᶠ s : ℂ in 𝓝 0, ‖dslope actualSmallFactor 0 s‖ < B :=
    hk.eventually (Iio_mem_nhds (lt_add_one _))
  obtain ⟨d, hd, hbound⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min d (1 / 6), Real.pi * B, lt_min hd (by norm_num), min_le_right _ _, ?_, ?_⟩
  · exact mul_pos Real.pi_pos (by dsimp [B]; positivity)
  intro s hs
  have hsd : ‖s‖ < d := hs.trans_le (min_le_left _ _)
  have hb := hbound (by simpa only [dist_zero_right] using hsd)
  have heq : nativeSmallCirclePeriod s - (Real.pi : ℂ) * I * s =
      frobeniusScale * s ^ 2 * dslope actualSmallFactor 0 s := by
    have h := sub_smul_dslope actualSmallFactor (0 : ℂ) s
    simp only [sub_zero, smul_eq_mul, actualSmallFactor_zero] at h
    rw [actualSmallPeriod_factor]
    unfold frobeniusScale
    linear_combination -(Real.pi : ℂ) * I * s * h
  rw [heq, norm_mul, norm_mul, norm_pow]
  have hp : ‖frobeniusScale‖ = Real.pi := by
    simp [frobeniusScale, abs_of_pos Real.pi_pos]
  rw [hp]
  nlinarith [mul_le_mul_of_nonneg_left hb.le (mul_nonneg Real.pi_pos.le (sq_nonneg ‖s‖))]

/-- The exact original J differs from its nonzero constant by a uniform log bound. -/
theorem originalJ_zero_log_bound :
    ∃ δ B : ℝ, 0 < δ ∧ δ ≤ actualFrobeniusRadius ∧ δ ≤ 1 ∧ 0 < B ∧
      ∀ s : ℂ, 0 < s.im → ‖s‖ < δ →
        ‖positiveNote9Period s + 24 / 5‖ ≤ B * ‖s‖ * (1 + ‖log s‖) := by
  obtain ⟨d, M, hd, hrad, hM, hrem⟩ := actualPeriod_frobenius_remainder_bounds
  let B := 1 / 2 + ‖actualPeriodFiniteCoefficient‖ + M
  refine ⟨min d 1, B, lt_min hd (by norm_num), (min_le_left _ _).trans hrad,
    min_le_right _ _, by dsimp [B]; positivity, ?_⟩
  intro s hi hs
  have hsd := lt_of_lt_of_le hs (min_le_left d 1)
  have hr : ‖s‖ ≤ 1 := (lt_of_lt_of_le hs (min_le_right d 1)).le
  have hF : s ∈ actualFrobeniusDomain := ⟨hi, hsd.trans_le hrad⟩
  have hJ : positiveNote9Period s = nativeLowerContourPeriod s := by
    rw [positiveNote9Period_eq, nativeNote9CWPeriod_eq (actualFrobenius_upper hF)]
  rw [hJ]
  have ht := (hrem s hi hsd).2
  have htri : ‖nativeLowerContourPeriod s + 24 / 5‖ ≤
      ‖nativeLowerContourPeriod s + 24 / 5 - s / 2 * log s -
        actualPeriodFiniteCoefficient * s‖ +
      ‖s / 2 * log s‖ + ‖actualPeriodFiniteCoefficient * s‖ := by
    calc
      _ = ‖(nativeLowerContourPeriod s + 24 / 5 - s / 2 * log s -
          actualPeriodFiniteCoefficient * s) + s / 2 * log s +
          actualPeriodFiniteCoefficient * s‖ := by congr 1; ring
      _ ≤ _ := by
        have h1 := norm_add_le
          (nativeLowerContourPeriod s + 24 / 5 - s / 2 * log s -
            actualPeriodFiniteCoefficient * s) (s / 2 * log s)
        have h2 := norm_add_le
          (nativeLowerContourPeriod s + 24 / 5 - s / 2 * log s -
            actualPeriodFiniteCoefficient * s + s / 2 * log s)
          (actualPeriodFiniteCoefficient * s)
        linarith
  have hlin : ‖s / 2 * log s‖ = ‖s‖ / 2 * ‖log s‖ := by
    simp only [norm_mul, norm_div, Complex.norm_ofNat]
  rw [hlin, norm_mul] at htri
  have hsq : ‖s‖ ^ 2 ≤ ‖s‖ := by nlinarith [norm_nonneg s]
  have hquad := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsq hM.le) (by positivity : 0 ≤ 1 + ‖log s‖)
  dsimp [B]
  nlinarith [norm_nonneg s, mul_nonneg
    (mul_nonneg (norm_nonneg actualPeriodFiniteCoefficient) (norm_nonneg s))
    (norm_nonneg (log s))]

/-- A uniform two-dimensional remainder for the original quotient. -/
theorem originalSchwarz_zero_log_remainder :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 / 10000 ∧ 0 < C ∧
      ∀ s : ℂ, 0 < s.im → ‖s‖ < δ →
        ‖originalSchwarzMap s + endpointSlope * s‖ ≤
          C * ‖s‖ ^ 2 * (1 + ‖log s‖) := by
  obtain ⟨dH, A, hdH, _, hA, hH⟩ := actualSmallCircle_quadratic_bound
  obtain ⟨dJ, B, hdJ, _, _, hB, hJ⟩ := originalJ_zero_log_bound
  let δ := min (min dH dJ) (1 / 10000)
  let C := 32 * (A + ‖endpointSlope‖ * B)
  refine ⟨δ, C, lt_min (lt_min hdH hdJ) (by norm_num), min_le_right _ _, ?_, ?_⟩
  · dsimp [C]; positivity
  intro s hi hs
  have hsH : ‖s‖ < dH := hs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hsJ : ‖s‖ < dJ := hs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hsS : ‖s‖ < 1 / 10000 := hs.trans_le (min_le_right _ _)
  have hΩ : s ∈ note9FullDomain := ⟨hi, by linarith⟩
  have hhat : actualHatPeriod s = nativeSmallCirclePeriod s :=
    actualHatPeriod_eq_smallCircle ⟨hi, hsS⟩
  have hlow := originalJ_norm_lower hΩ
  have hn := originalJ_ne_zero hΩ
  have heq : originalSchwarzMap s + endpointSlope * s =
      (actualHatPeriod s - (Real.pi : ℂ) * I * s +
        endpointSlope * s * (positiveNote9Period s + 24 / 5)) / positiveNote9Period s := by
    unfold originalSchwarzMap endpointSlope
    field_simp [hn]
    ring
  rw [heq, norm_div]
  have hnum : ‖actualHatPeriod s - (Real.pi : ℂ) * I * s +
      endpointSlope * s * (positiveNote9Period s + 24 / 5)‖ ≤
      A * ‖s‖ ^ 2 + ‖endpointSlope‖ * ‖s‖ * (B * ‖s‖ * (1 + ‖log s‖)) := by
    apply (norm_add_le _ _).trans
    rw [hhat, norm_mul, norm_mul]
    exact add_le_add (hH s hsH) (mul_le_mul_of_nonneg_left (hJ s hi hsJ) (by positivity))
  have hden : ‖actualHatPeriod s - (Real.pi : ℂ) * I * s +
      endpointSlope * s * (positiveNote9Period s + 24 / 5)‖ / ‖positiveNote9Period s‖ ≤
      32 * (A * ‖s‖ ^ 2 + ‖endpointSlope‖ * ‖s‖ *
        (B * ‖s‖ * (1 + ‖log s‖))) := by
    apply (div_le_div_of_nonneg_right hnum (norm_nonneg _)).trans
    rw [div_le_iff₀ (norm_pos_iff.mpr hn)]
    nlinarith [mul_le_mul_of_nonneg_left hlow
      (by positivity : 0 ≤ 32 * (A * ‖s‖ ^ 2 + ‖endpointSlope‖ * ‖s‖ *
        (B * ‖s‖ * (1 + ‖log s‖))))]
  apply hden.trans
  dsimp [C]
  nlinarith [mul_nonneg (mul_nonneg hA.le (sq_nonneg ‖s‖)) (norm_nonneg (log s))]

lemma clog_norm_le_radial (s : ℂ) : ‖log s‖ ≤ |Real.log ‖s‖| + Real.pi := by
  have h := Complex.norm_le_abs_re_add_abs_im (log s)
  rw [Complex.log_re, Complex.log_im] at h
  linarith [Complex.abs_arg_le_pi s]

/-- The logarithmic coefficient is absorbed uniformly in the complex angle. -/
lemma radial_log_absorption (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      C * r ^ 2 * (1 + |Real.log r| + Real.pi) ≤ r ^ (3 / 2 : ℝ) := by
  have hpow : Tendsto (fun r : ℝ => r ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuousAt_rpow_const (0 : ℝ) (1 / 2 : ℝ)
      (Or.inr (by norm_num))).tendsto.mono_left nhdsWithin_le_nhds
  have hlog := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)
  have hlim : Tendsto (fun r : ℝ => C * r ^ (1 / 2 : ℝ) *
      (1 + |Real.log r| + Real.pi)) (𝓝[>] 0) (𝓝 0) := by
    have hh := ((hpow.sub hlog).add (hpow.mul_const Real.pi)).const_mul C
    have hh' : Tendsto (fun r : ℝ => C * (r ^ (1 / 2 : ℝ) -
        Real.log r * r ^ (1 / 2 : ℝ) + r ^ (1 / 2 : ℝ) * Real.pi))
        (𝓝[>] 0) (𝓝 0) := by simpa using hh
    apply hh'.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hr
    rw [abs_of_nonpos (Real.log_nonpos hr.1.le hr.2.le)]
    ring
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0,
      C * r ^ (1 / 2 : ℝ) * (1 + |Real.log r| + Real.pi) < 1 :=
    hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨δ, hδ, hbound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  refine ⟨δ, hδ, ?_⟩
  intro r hr hrd
  have hbr : C * r ^ (1 / 2 : ℝ) * (1 + |Real.log r| + Real.pi) < 1 :=
    hbound ⟨hr, hrd⟩
  have hb := hbr.le
  have hp := Real.rpow_pos_of_pos hr (3 / 2 : ℝ)
  have hm := mul_le_mul_of_nonneg_right hb hp.le
  have hex : r ^ (1 / 2 : ℝ) * r ^ (3 / 2 : ℝ) = r ^ 2 := by
    rw [← Real.rpow_add hr]
    norm_num
  calc
    C * r ^ 2 * (1 + |Real.log r| + Real.pi) =
        (C * r ^ (1 / 2 : ℝ) * (1 + |Real.log r| + Real.pi)) * r ^ (3 / 2 : ℝ) := by
      rw [← hex]; ring
    _ ≤ _ := by simpa using hm

theorem originalSchwarz_zero_endpoint_rate :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 10000 ∧
      ∀ s : ℂ, 0 < s.im → ‖s‖ < δ →
        ‖originalSchwarzMap s + endpointSlope * s‖ ≤ ‖s‖ ^ (3 / 2 : ℝ) := by
  obtain ⟨d, C, hd, hsmall, hC, hbound⟩ := originalSchwarz_zero_log_remainder
  obtain ⟨e, he, habs⟩ := radial_log_absorption C
  refine ⟨min d e, lt_min hd he, (min_le_left _ _).trans hsmall, ?_⟩
  intro s hi hs
  have hr : 0 < ‖s‖ := norm_pos_iff.mpr (by
    intro hz; simp only [hz, zero_im] at hi; exact lt_irrefl _ hi)
  apply (hbound s hi (hs.trans_le (min_le_left _ _))).trans
  have hlog : 1 + ‖log s‖ ≤ 1 + |Real.log ‖s‖| + Real.pi := by
    linarith [clog_norm_le_radial s]
  exact (mul_le_mul_of_nonneg_left hlog
    (mul_nonneg hC.le (sq_nonneg ‖s‖))).trans
      (habs ‖s‖ hr (hs.trans_le (min_le_right _ _)))

end WP.Analysis.PainleveEndpointRates
