import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPositiveAiryTailDensity
import Papers.WP.Proof.Analysis.Painleve.GIKM.WeightedCauchySchur

/-! Weighted cross kernels at the transverse Airy segment and saddle junction. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Set PainleveCauchyActual
open scoped ENNReal

/-- The positive tail as read from its far endpoint, with its original half phase. -/
def kapaevPositiveTailToSaddleKernel (a ρ ε : ℝ) (p : ℝ × ℝ) : ℂ :=
  if p.2 ∈ Ioo 0 (3 - ρ) then
    let s := 3 - ρ - p.2
    (a : ℂ) * kapaevPositiveAiryTailHalfPhase a ρ s /
      (kapaevPositiveAiryTailPoint a ρ s - saddleContour a (ε * p.1))
  else 0

/-- The original saddle line element and half phase at a receiving point on the positive tail. -/
def kapaevSaddleToPositiveTailKernel (a ρ ε : ℝ) (p : ℝ × ℝ) : ℂ :=
  if p.1 ∈ Ioo 0 (3 - ρ) then
    (saddleContourDeriv a (ε * p.2) * kapaevSaddleHalfPhase a (ε * p.2)) /
      (saddleContour a (ε * p.2) - kapaevPositiveAiryTailPoint a ρ (3 - ρ - p.1))
  else 0

private lemma norm_kapaevPositiveAiryTailHalfPhase_le_one {a ρ t : ℝ}
    (h : KapaevMixedContourScale a ρ) (ht : t ∈ Ioo 0 (3 - ρ)) :
    ‖kapaevPositiveAiryTailHalfPhase a ρ (3 - ρ - t)‖ ≤ 1 := by
  let s := 3 - ρ - t
  have hs : 0 ≤ s := sub_nonneg.mpr ht.2.le
  have hr : 0 < a * (ρ + s) :=
    mul_pos h.positiveScale (add_pos_of_pos_of_nonneg h.positiveRadius hs)
  have he : a * (ρ + s) ≤ 3 * a := by
    have hR : ρ + s ≤ 3 := by dsimp only [s]; linarith only [ht.1]
    exact (mul_le_mul_of_nonneg_left hR h.positiveScale.le).trans_eq (by ring)
  rw [kapaevPositiveAiryTailHalfPhase, Complex.norm_exp, Real.exp_le_one_iff]
  exact (kapaevG_re_on_positiveAiryTail_le hr he).trans (by
    exact mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [h.positiveScale]) (by positivity))

/-- The positive source kernel has the scale-free inverse-sum bound. -/
theorem norm_kapaevPositiveTailToSaddleKernel_le {a ρ ε : ℝ} (h : KapaevMixedContourScale a ρ)
    (hε : |ε| = 1) {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    ‖kapaevPositiveTailToSaddleKernel a ρ ε (q, t)‖ ≤ 2 / (q + t) := by
  have ha := h.positiveScale
  unfold kapaevPositiveTailToSaddleKernel
  by_cases hT : t ∈ Ioo 0 (3 - ρ)
  · rw [ite_eq_left hT, norm_div, norm_mul, norm_real,
      Real.norm_eq_abs, abs_of_pos h.positiveScale, norm_sub_rev]
    have hBound := kapaevPositiveAiryTailPoint_saddle_distance (ρ := ρ) h.positiveScale
      (3 - ρ - t) (ε * q)
    rw [show (3 - ρ - (3 - ρ - t)) = t by ring, abs_mul, hε, abs_of_pos hq, one_mul] at hBound
    have hD : 0 < a / 2 * (t + q) := by positivity
    calc
      _ ≤ (a * 1) / (a / 2 * (t + q)) := div_le_div₀
        (by positivity) (mul_le_mul_of_nonneg_left
          (norm_kapaevPositiveAiryTailHalfPhase_le_one h hT) h.positiveScale.le) hD hBound
      _ = _ := by field_simp [h.positiveScale.ne', (add_pos ht hq).ne', (add_pos hq ht).ne']; ring
  · rw [ite_eq_right hT, norm_zero]
    positivity

/-- The saddle cross kernel retains the original exponential half phase. -/
theorem norm_kapaevSaddleToPositiveTailKernel_gaussian_le {a ρ ε : ℝ} (h : KapaevMixedContourScale a ρ)
    (hε : |ε| = 1) {t q : ℝ} (ht : 0 < t) (hq : 0 < q) :
    ‖kapaevSaddleToPositiveTailKernel a ρ ε (t, q)‖ ≤
      (3224 * Real.exp (-(24 / 5 : ℝ) * saddleScale a)) / (t + q) := by
  have ha := h.positiveScale
  unfold kapaevSaddleToPositiveTailKernel
  by_cases hT : t ∈ Ioo 0 (3 - ρ)
  · rw [ite_eq_left hT, norm_div, norm_mul]
    let x := ε * q
    have hDeriv : ‖saddleContourDeriv a x‖ ≤ 806 * a * (1 + |x|) := by
      have hTangent := norm_saddleContourDeriv_sub_le h.positiveScale.le x 0
      rw [sub_zero] at hTangent
      have hZ : ‖saddleContourDeriv a 0‖ = 6 * a := by
        rw [saddleContourDeriv_zero, norm_mul, norm_I, mul_one,
          show (-6 : ℂ) * (a : ℂ) = ((-6 * a : ℝ) : ℂ) by push_cast; rfl,
          norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith only [h.positiveScale])]
        ring
      have hSplit : ‖saddleContourDeriv a x‖ ≤
          ‖saddleContourDeriv a x - saddleContourDeriv a 0‖ + ‖saddleContourDeriv a 0‖ := by
        simpa only [sub_add_cancel] using norm_add_le
          (saddleContourDeriv a x - saddleContourDeriv a 0) (saddleContourDeriv a 0)
      rw [hZ] at hSplit
      nlinarith only [hSplit, hTangent, h.positiveScale, abs_nonneg x]
    have hPhase := norm_kapaevSaddleHalfPhase_one_add_abs_le h.large x
    have hNum : ‖saddleContourDeriv a x‖ * ‖kapaevSaddleHalfPhase a x‖ ≤
        1612 * a * Real.exp (-(24 / 5 : ℝ) * saddleScale a) := by
      calc
        _ ≤ (806 * a * (1 + |x|)) * ‖kapaevSaddleHalfPhase a x‖ :=
          mul_le_mul_of_nonneg_right hDeriv (norm_nonneg _)
        _ = (806 * a) * ((1 + |x|) * ‖kapaevSaddleHalfPhase a x‖) := by ring
        _ ≤ (806 * a) * (2 * Real.exp (-(24 / 5 : ℝ) * saddleScale a)) :=
          mul_le_mul_of_nonneg_left hPhase (by linarith only [h.positiveScale])
        _ = _ := by ring
    have hBound := kapaevPositiveAiryTailPoint_saddle_distance (ρ := ρ) h.positiveScale
      (3 - ρ - t) x
    rw [show (3 - ρ - (3 - ρ - t)) = t by ring,
      show |x| = q by dsimp only [x]; rw [abs_mul, hε, abs_of_pos hq, one_mul]] at hBound
    have hD : 0 < a / 2 * (t + q) := by positivity
    calc
      _ ≤ (1612 * a * Real.exp (-(24 / 5 : ℝ) * saddleScale a)) / (a / 2 * (t + q)) :=
        div_le_div₀ (by positivity) hNum hD hBound
      _ = _ := by field_simp [h.positiveScale.ne', (add_pos ht hq).ne']; ring
  · rw [ite_eq_right hT, norm_zero]
    positivity

/-- The saddle source derivative has the scale-independent inverse-sum bound. -/
theorem norm_kapaevSaddleToPositiveTailKernel_le {a ρ ε : ℝ} (h : KapaevMixedContourScale a ρ)
    (hε : |ε| = 1) {t q : ℝ} (ht : 0 < t) (hq : 0 < q) :
    ‖kapaevSaddleToPositiveTailKernel a ρ ε (t, q)‖ ≤ 3224 / (t + q) := by
  have hE : Real.exp (-(24 / 5 : ℝ) * saddleScale a) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [saddleScale_pos h.positiveScale])
  refine (norm_kapaevSaddleToPositiveTailKernel_gaussian_le h hε ht hq).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hE) (add_nonneg ht.le hq.le)

end WP.Analysis.PainleveKapaevSaddleActual
