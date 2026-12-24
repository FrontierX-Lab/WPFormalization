import Papers.WP.Proof.Analysis.Painleve.CCH.ActualSchwarzEndpointCapture
import Papers.WP.Proof.Analysis.Painleve.CCH.ActualSchwarzEndpointRates

/-! Literal inverse endpoint errors with coefficient one, supplied by the
actual logarithmic remainder and genuine small-image endpoint capture. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveEndpointInverse
open Complex Set Filter Metric
open PainleveEndpointRates PainleveGlobalPeriods PainleveOriginalSchwarz
open PainleveGlobalUnivalence PainleveUnboundedSchwarz PainleveSchwarzMiddle
open PainleveNote9FullDomain PainleveAdjacentPeriod
open WP.Topology.JordanDisk
open scoped _root_.Topology

/-- The same positive inverse coefficient at both endpoints in paper (121). -/
def endpointInverseSlope : ℂ := 24 * I / (5 * (Real.pi : ℂ))

lemma endpoint_slopes_product : endpointSlope * endpointInverseSlope = -1 := by
  unfold endpointSlope endpointInverseSlope
  field_simp
  rw [I_sq]

lemma endpointSlope_norm_lower : (1 / 2 : ℝ) ≤ ‖endpointSlope‖ := by
  rw [endpointSlope, norm_div, norm_mul, norm_mul, norm_I, mul_one,
    Complex.norm_ofNat, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  linarith [Real.pi_gt_three]

lemma endpointInverseSlope_norm_upper : ‖endpointInverseSlope‖ ≤ 2 := by
  rw [endpointInverseSlope, norm_div, norm_mul, norm_mul, norm_I, mul_one,
    Complex.norm_ofNat, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  apply (div_le_iff₀ (by positivity : 0 < 5 * Real.pi)).mpr
  linarith [Real.pi_gt_three]

/-- A stronger coefficient follows by shrinking the actual uniform log neighborhood. -/
theorem global_schwarz_strong_endpoint_errors :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ s : ℂ, 0 < s.im →
      (‖s‖ < δ → ‖globalOriginalSchwarz s + endpointSlope * s‖ ≤
        ‖s‖ ^ (3 / 2 : ℝ) / 16) ∧
      (‖s + 4 / 3‖ < δ →
        ‖globalOriginalSchwarz s - 1 - endpointSlope * (s + 4 / 3)‖ ≤
          ‖s + 4 / 3‖ ^ (3 / 2 : ℝ) / 16) := by
  obtain ⟨d, C, hd, hsmall, hC, hlog⟩ := originalSchwarz_zero_log_remainder
  obtain ⟨e, he, habs⟩ := radial_log_absorption (16 * C)
  let δ := min d (min e (1 / 10000))
  have hδ : 0 < δ := lt_min hd (lt_min he (by norm_num))
  have hδd : δ ≤ d := min_le_left _ _
  have hδe : δ ≤ e := (min_le_right _ _).trans (min_le_left _ _)
  have hδsmall : δ ≤ 1 / 10000 := (min_le_right _ _).trans (min_le_right _ _)
  have hzero : ∀ s : ℂ, 0 < s.im → ‖s‖ < δ →
      ‖globalOriginalSchwarz s + endpointSlope * s‖ ≤ ‖s‖ ^ (3 / 2 : ℝ) / 16 := by
    intro s hi hs
    have hp : 0 < ‖s‖ := norm_pos_iff.mpr (by
      intro hz
      simp [hz] at hi)
    have hΩ : s ∈ note9FullDomain := ⟨hi, by linarith⟩
    rw [globalOriginalSchwarz_eq_local hΩ]
    have hl := hlog s hi (hs.trans_le hδd)
    have hh := habs ‖s‖ hp (hs.trans_le hδe)
    have heq := clog_norm_le_radial s
    have hb : C * ‖s‖ ^ 2 * (1 + ‖log s‖) ≤
        C * ‖s‖ ^ 2 * (1 + |Real.log ‖s‖| + Real.pi) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    nlinarith
  refine ⟨δ, hδ, by linarith, ?_⟩
  intro s hi
  refine ⟨hzero s hi, ?_⟩
  intro hs
  have hlens := near_minus_mem_reflectionLens hi (by linarith)
  have hΦ : 0 < (periodReflection s).im := by rwa [periodReflection_im]
  have hΦsmall : ‖periodReflection s‖ < δ := by rwa [periodReflection_endpoint_norm]
  have hb := hzero (periodReflection s) hΦ hΦsmall
  rw [globalOriginalSchwarz_eq_local hlens.2, periodReflection_endpoint_norm] at hb
  rw [globalOriginalSchwarz_eq_local hlens.1, reflected_endpoint_error hlens,
    norm_neg, norm_star]
  exact hb

/-- Pure finite error conversion; the actual callers below supply every hypothesis. -/
lemma linear_inverse_three_halves {z w a b : ℂ} (hz : ‖z‖ ≤ 1)
    (ha : (1 / 2 : ℝ) ≤ ‖a‖) (hb : ‖b‖ ≤ 2) (hab : a * b = -1)
    (he : ‖w + a * z‖ ≤ ‖z‖ ^ (3 / 2 : ℝ) / 16) :
    ‖z - b * w‖ ≤ ‖w‖ ^ (3 / 2 : ℝ) := by
  have hp : ‖z‖ ^ (3 / 2 : ℝ) ≤ ‖z‖ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
      (norm_nonneg z) hz (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have ht := norm_sub_le (w + a * z) w
  rw [show w + a * z - w = a * z by ring, norm_mul] at ht
  have hlow := mul_le_mul_of_nonneg_right ha (norm_nonneg z)
  have hzw : ‖z‖ ≤ 4 * ‖w‖ := by nlinarith [norm_nonneg w]
  have hpow := Real.rpow_le_rpow (norm_nonneg z) hzw
    (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hfour : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) 2]
    norm_num
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (norm_nonneg w), hfour] at hpow
  have hid : z - b * w = -b * (w + a * z) := by
    linear_combination z * hab
  rw [hid, norm_mul, norm_neg]
  have hh := mul_le_mul hb he (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith

/-- One choice supplies both inverse errors, the old forward errors and beta1 cutoffs. -/
theorem actual_schwarz_endpoint_inverse_rates :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 100 ∧
      0 < originalBeta1 η ∧ 0 < originalBeta1 (η / 2) ∧
      ∀ s : ℂ, 0 < s.im →
        (‖s‖ < 2 * η →
          ‖globalOriginalSchwarz s + endpointSlope * s‖ ≤ ‖s‖ ^ (3 / 2 : ℝ)) ∧
        (‖s + 4 / 3‖ < 2 * η →
          ‖globalOriginalSchwarz s - 1 - endpointSlope * (s + 4 / 3)‖ ≤
            ‖s + 4 / 3‖ ^ (3 / 2 : ℝ)) ∧
        (‖globalOriginalSchwarz s‖ < η →
          ‖s - endpointInverseSlope * globalOriginalSchwarz s‖ ≤
            ‖globalOriginalSchwarz s‖ ^ (3 / 2 : ℝ)) ∧
        (‖1 - globalOriginalSchwarz s‖ < η →
          ‖s + 4 / 3 - endpointInverseSlope * (1 - globalOriginalSchwarz s)‖ ≤
            ‖1 - globalOriginalSchwarz s‖ ^ (3 / 2 : ℝ)) := by
  obtain ⟨δ, hδ, hδ1, hstrong⟩ := global_schwarz_strong_endpoint_errors
  obtain ⟨e, he, hcapture⟩ := actual_schwarz_endpoint_capture δ hδ
  obtain ⟨η68, hη68, hsmall68, hforward⟩ := globalOriginalSchwarz_endpoint_rates
  let η := min e (min η68 (1 / 200))
  have hη : 0 < η := lt_min he (lt_min hη68 (by norm_num))
  have hηe : η ≤ e := min_le_left _ _
  have hη68le : η ≤ η68 := (min_le_right _ _).trans (min_le_left _ _)
  have hηsmall : η < 1 / 100 := by
    have hh : η ≤ 1 / 200 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hβ := originalBeta1_eta1 η hη hηsmall
  refine ⟨η, hη, hηsmall, hβ.1, hβ.2, ?_⟩
  intro s hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hs
    exact (hforward s hi).1 (by linarith)
  · intro hs
    exact (hforward s hi).2 (by linarith)
  · intro hs
    have hnear := (hcapture s hi).1 (hs.trans_le hηe)
    exact linear_inverse_three_halves (hnear.le.trans hδ1) endpointSlope_norm_lower
      endpointInverseSlope_norm_upper endpoint_slopes_product ((hstrong s hi).1 hnear)
  · intro hs
    have hm : ‖globalOriginalSchwarz s - 1‖ < e := by
      rw [norm_sub_rev]
      exact hs.trans_le hηe
    have hnear := (hcapture s hi).2 hm
    have hbound := (hstrong s hi).2 hnear
    have heq : 1 - globalOriginalSchwarz s + endpointSlope * (s + 4 / 3) =
        -(globalOriginalSchwarz s - 1 - endpointSlope * (s + 4 / 3)) := by ring
    apply linear_inverse_three_halves (hnear.le.trans hδ1) endpointSlope_norm_lower
      endpointInverseSlope_norm_upper endpoint_slopes_product
    rwa [heq, norm_neg]

/-- This inverse is exactly the inverse of the proved same-Kg homeomorphism. -/
def actualSchwarzInverse (t : boundedJordanDomain originalSchwarzCurve) : ℂ :=
  (actualGlobalSchwarzHomeomorph.symm t : ℂ)

lemma actualSchwarzInverse_memH (t : boundedJordanDomain originalSchwarzCurve) :
    0 < (actualSchwarzInverse t).im := (actualGlobalSchwarzHomeomorph.symm t).property

lemma actualSchwarzInverse_apply (t : boundedJordanDomain originalSchwarzCurve) :
    globalOriginalSchwarz (actualSchwarzInverse t) = t := by
  rw [actualSchwarzInverse, ← actualGlobalSchwarzHomeomorph_val]
  exact congrArg Subtype.val (actualGlobalSchwarzHomeomorph.apply_symm_apply t)

/-- Literal paper (121), on its actual inverse domain and with the original signs. -/
theorem actual_paper121_endpoint_inverse :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 100 ∧
      0 < originalBeta1 η ∧ 0 < originalBeta1 (η / 2) ∧
      ∀ t : ℂ, ‖t‖ < η →
        (∀ ht : t ∈ boundedJordanDomain originalSchwarzCurve,
          ‖actualSchwarzInverse ⟨t, ht⟩ - 24 * I / (5 * (Real.pi : ℂ)) * t‖ ≤
            ‖t ^ (3 / 2 : ℂ)‖) ∧
        (∀ ht : 1 - t ∈ boundedJordanDomain originalSchwarzCurve,
          ‖actualSchwarzInverse ⟨1 - t, ht⟩ + 4 / 3 -
            24 * I / (5 * (Real.pi : ℂ)) * t‖ ≤ ‖t ^ (3 / 2 : ℂ)‖) := by
  obtain ⟨η, hη, hsmall, hβ, hβhalf, hrates⟩ := actual_schwarz_endpoint_inverse_rates
  refine ⟨η, hη, hsmall, hβ, hβhalf, ?_⟩
  intro t ht
  constructor
  · intro hD
    have hh := (hrates (actualSchwarzInverse ⟨t, hD⟩)
      (actualSchwarzInverse_memH _)).2.2.1
    rw [actualSchwarzInverse_apply] at hh
    simpa only [endpointInverseSlope, norm_complex_three_halves] using hh ht
  · intro hD
    have hh := (hrates (actualSchwarzInverse ⟨1 - t, hD⟩)
      (actualSchwarzInverse_memH _)).2.2.2
    rw [actualSchwarzInverse_apply, show 1 - (1 - t) = t by ring] at hh
    simpa only [endpointInverseSlope, norm_complex_three_halves] using hh ht

end WP.Analysis.PainleveEndpointInverse
