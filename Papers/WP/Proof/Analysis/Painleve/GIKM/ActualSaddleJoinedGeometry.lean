import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleJoinedPhase

/-! Uniform elementary bounds on the actual joined spectral path. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Set PainleveInfinityActual PainleveSpectralConeActual

/-- Both original turning points are separated quadratically from the joined tail. -/
theorem saddleJoinedPath_turning_gaps {a Q θ R σ t : ℝ}
    (ha : 0 < a) (hR : 24 ≤ R) (hSqrt : Q ≤ Real.sqrt R)
    (hσ : σ = 1 ∨ σ = -1) (ht : 1 ≤ t) :
    let z := saddleJoinedPath a Q θ R σ t
    (a / 2) * t ^ 2 ≤ ‖z - a‖ ∧ (a / 2) * t ^ 2 ≤ ‖z + 2 * a‖ := by
  by_cases hT : t ≤ Q
  · rw [saddleJoinedPath, ite_eq_left hT]
    let z := saddleContour a (-σ * t)
    have hDir : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have ht₀ := zero_le_one.trans ht
    have hAbs : |-σ * t| = t := by rw [abs_mul, abs_neg, hDir, one_mul, abs_of_nonneg ht₀]
    have hP := saddleP_ge_abs (-σ * t)
    rw [hAbs] at hP
    have hIm : |z.im| = 6 * a * saddleP (-σ * t) * t := by
      change |(saddleContour a (-σ * t)).im| = _
      have hP₀ : 0 ≤ saddleP (-(σ * t)) := by simpa only [neg_mul] using ht₀.trans hP
      simp [saddleContour_im, abs_mul, hDir, abs_of_nonneg ht₀, abs_of_nonneg ha.le,
        abs_of_nonneg hP₀]
    have hLower : (a / 2) * t ^ 2 ≤ |z.im| := by
      rw [hIm]
      have h := mul_le_mul_of_nonneg_right hP (zero_le_one.trans ht)
      have hA := mul_le_mul_of_nonneg_left h (show 0 ≤ 6 * a by positivity)
      nlinarith only [hA, mul_nonneg ha.le (sq_nonneg t)]
    constructor
    · refine hLower.trans ?_
      simpa only [sub_im, ofReal_im, sub_zero] using abs_im_le_norm (z - (a : ℂ))
    · change _ ≤ ‖z + 2 * (a : ℂ)‖
      refine hLower.trans ?_
      simpa [add_im, mul_im] using abs_im_le_norm (z + 2 * (a : ℂ))
  · rw [saddleJoinedPath, ite_eq_right hT]
    let u := Real.sqrt R + (t - Q)
    let r := saddleJoinedRadius a Q R t
    let z := spectralConeRay r (σ * θ)
    have ht₀ : 0 ≤ t := zero_le_one.trans ht
    have hU : t ≤ u := by dsimp [u]; linarith
    have hR' : Real.sqrt R ≤ u := by dsimp [u]; linarith [le_of_not_ge hT]
    have hr : r = a * u ^ 2 := rfl
    have hr₀ : 0 ≤ r := by rw [hr]; positivity
    have hScale := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀ hU 2) ha.le
    have hR0 := pow_le_pow_left₀ (Real.sqrt_nonneg R) hR' 2
    rw [Real.sq_sqrt (by linarith : 0 ≤ R)] at hR0
    have hBig : 24 * a ≤ r := by rw [hr, mul_comm (24 : ℝ)]; exact mul_le_mul_of_nonneg_left (hR.trans hR0) ha.le
    have hz : ‖z‖ = r := spectralConeRay_norm hr₀ _
    have h₁ := norm_sub_norm_le z (a : ℂ)
    have h₂ := norm_sub_norm_le z (-(2 * (a : ℂ)))
    rw [hz, norm_real, Real.norm_eq_abs, abs_of_nonneg ha.le] at h₁
    rw [hz, norm_neg, norm_mul, Complex.norm_two, norm_real, Real.norm_eq_abs, abs_of_nonneg ha.le,
      sub_neg_eq_add] at h₂
    have hLower : (a / 2) * t ^ 2 ≤ r / 2 := by rw [hr]; linarith only [hScale]
    exact ⟨hLower.trans (by linarith only [hBig, ha, h₁]),
      hLower.trans (by linarith only [hBig, ha, h₂])⟩

/-- The actual model spectral gap is at least cubic on the joined tail. -/
theorem saddleJoinedPath_spectral_gap {a Q θ R σ t : ℝ}
    (ha : 0 < a) (hR : 24 ≤ R) (hSqrt : Q ≤ Real.sqrt R)
    (hσ : σ = 1 ∨ σ = -1) (ht : 1 ≤ t) :
    a * Real.sqrt (a / 2) * t ^ 3 ≤
      ‖saddleSpectralModelEigenvalue a (saddleJoinedPath a Q θ R σ t)‖ := by
  let z := saddleJoinedPath a Q θ R σ t
  obtain ⟨hSimple, hDouble⟩ := saddleJoinedPath_turning_gaps (θ := θ) ha hR hSqrt hσ ht
  have hRoot : ‖branchRoot (z + 2 * (a : ℂ))‖ = Real.sqrt ‖z + 2 * (a : ℂ)‖ := by
    have h := congrArg norm (branchRoot_sq (z + 2 * (a : ℂ)))
    rw [norm_pow] at h
    rw [← h, Real.sqrt_sq (norm_nonneg _)]
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hSqrt2 : Real.sqrt (a / 2) * t ≤ ‖branchRoot (z + 2 * (a : ℂ))‖ := by
    rw [hRoot, ← Real.sqrt_sq ht₀, ← Real.sqrt_mul (by positivity : 0 ≤ a / 2)]
    exact Real.sqrt_le_sqrt hDouble
  change _ ≤ ‖saddleSpectralModelEigenvalue a z‖
  rw [saddleSpectralModelEigenvalue, norm_mul, norm_mul, Complex.norm_two]
  calc
    _ = (2 * ((a / 2) * t ^ 2)) * (Real.sqrt (a / 2) * t) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hSimple (by norm_num)) hSqrt2
      (by positivity) (by positivity)

end WP.Analysis.PainleveKapaevSaddleActual
