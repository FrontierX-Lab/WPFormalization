import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevAiryExteriorRays
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleTurningDiskSeparation

/-! The literal cross-contour kernels between the original saddle and left Airy rays. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Set

/-- The same left ray in a dimensionless radius proportional to its physical length. -/
def kapaevAiryScaledLeftRay (a ε r : ℝ) : ℂ :=
  (a : ℂ) * (r * kapaevAiryLeftHalfDirection ε ^ 2 - 2)

/-- The original left ray is unchanged under the exact radius substitution. -/
theorem kapaevAiryScaledLeftRay_eq {a ε r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    kapaevAiryScaledLeftRay a ε r = kapaevAiryLeftRay a ε (Real.sqrt (a * r)) := by
  rw [kapaevAiryScaledLeftRay, kapaevAiryLeftRay, mul_pow, ← ofReal_pow,
    Real.sq_sqrt (mul_nonneg ha.le hr), ofReal_mul]
  ring

/-- The actual left ray stays at a quadratic real separation from the original saddle. -/
theorem kapaevAiryScaledLeftRay_saddle_distance {a ε r : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1)
    (hr : 0 ≤ r) (q : ℝ) :
    a / 2 * (1 + q ^ 2 + r) ≤ ‖saddleContour a q - kapaevAiryScaledLeftRay a ε r‖ := by
  have hRay : (kapaevAiryScaledLeftRay a ε r).re = -2 * a - a * r / 2 := by
    rw [kapaevAiryScaledLeftRay_eq ha hr, kapaevAiryLeftRay_re hε,
      Real.sq_sqrt (mul_nonneg ha.le hr)]
  have hD₀ := saddleD_ge_one q
  have hD₂ := saddleD_ge_sq q
  have h := Complex.re_le_norm (saddleContour a q - kapaevAiryScaledLeftRay a ε r)
  rw [sub_re, saddleContour_re, hRay] at h
  have hA₀ := mul_le_mul_of_nonneg_left hD₀ ha.le
  have hA₂ := mul_le_mul_of_nonneg_left hD₂ ha.le
  nlinarith only [h, hA₀, hA₂, ha]

lemma norm_kapaevAiryLeftRay_tangent {ε : ℝ} (hε : ε ^ 2 = 1) :
    ‖kapaevAiryLeftHalfDirection ε ^ 2‖ = 1 := by
  let w := kapaevAiryLeftHalfDirection ε
  have hW := kapaevAiryLeftHalfDirection_cubed hε
  have hC : ‖w‖ ^ 3 = 1 := by
    rw [← norm_pow, show w ^ 3 = -1 from hW, norm_neg, norm_one]
  have h1 : ‖w‖ = 1 := by
    rcases lt_trichotomy ‖w‖ 1 with h | h | h
    · have hh := pow_lt_pow_left₀ h (norm_nonneg w) (by norm_num : (3 : ℕ) ≠ 0)
      norm_num [hC] at hh
    · exact h
    · have hh := pow_lt_pow_left₀ h (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (3 : ℕ) ≠ 0)
      norm_num [hC] at hh
  change ‖w ^ 2‖ = 1
  rw [norm_pow, h1, one_pow]

/-- The literal normalized-radius exterior density has the original constant tangent. -/
theorem kapaevAiryScaledLeftRay_hasDerivAt (a ε r : ℝ) :
    HasDerivAt (kapaevAiryScaledLeftRay a ε)
      ((a : ℂ) * kapaevAiryLeftHalfDirection ε ^ 2) r := by
  unfold kapaevAiryScaledLeftRay
  have h := (hasDerivAt_id r).ofReal_comp.mul_const (kapaevAiryLeftHalfDirection ε ^ 2)
  convert! (h.sub_const (2 : ℂ)).const_mul (a : ℂ) using 1
  simp only [ofReal_one, one_mul]

/-- The cross kernel from the original exterior ray to the original saddle. -/
theorem norm_kapaevAiryLeftRay_to_saddle_kernel_le {a ε r : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1)
    (hr : 0 ≤ r) (q : ℝ) :
    ‖((a : ℂ) * kapaevAiryLeftHalfDirection ε ^ 2) /
        (kapaevAiryScaledLeftRay a ε r - saddleContour a q)‖ ≤ 2 / (1 + q ^ 2 + r) := by
  have hPos : 0 < 1 + q ^ 2 + r := by positivity
  have hChord := kapaevAiryScaledLeftRay_saddle_distance ha hε hr q
  rw [norm_div, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ha,
    norm_kapaevAiryLeftRay_tangent hε, mul_one, norm_sub_rev]
  calc
    _ ≤ a / (a / 2 * (1 + q ^ 2 + r)) :=
      div_le_div_of_nonneg_left ha.le (by positivity) hChord
    _ = _ := by field_simp [ha.ne', hPos.ne']

/-- The same physical separation bounds the reverse kernel with the actual saddle tangent. -/
theorem norm_saddle_to_kapaevAiryLeftRay_kernel_le {a ε r : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1)
    (hr : 0 ≤ r) (q : ℝ) :
    ‖saddleContourDeriv a q / (saddleContour a q - kapaevAiryScaledLeftRay a ε r)‖ ≤
      180 * (1 + |q|) / (1 + q ^ 2 + r) := by
  have hPos : 0 < 1 + q ^ 2 + r := by positivity
  have hChord := kapaevAiryScaledLeftRay_saddle_distance ha hε hr q
  rw [norm_div]
  calc
    _ ≤ (90 * a * (1 + |q|)) / ‖saddleContour a q - kapaevAiryScaledLeftRay a ε r‖ :=
      div_le_div_of_nonneg_right (saddleContourDeriv_bound ha q) (norm_nonneg _)
    _ ≤ (90 * a * (1 + |q|)) / (a / 2 * (1 + q ^ 2 + r)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hChord
    _ = _ := by
      field_simp [ha.ne', hPos.ne']
      norm_num

end WP.Analysis.PainleveKapaevSaddleActual
