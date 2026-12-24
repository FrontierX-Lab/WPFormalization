import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleJoinedGeometry
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleSpectralDataRates
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleExactModeRelativeGauge

/-! The exact original spectral basis stays nonsingular on the joined physical tail. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix PainleveInfinityActual PainleveKapaevActual

/-- Explicit gap and perturbation conditions control the original two denominators and root sheet. -/
theorem original_mode_tail_admissibility {a C t : ℝ} {z : ℂ}
    (ha : 2 ≤ a) (hC : 0 ≤ C) (hCA : 4 * C ≤ a) (ht : 1 ≤ t)
    (hA : (a / 2) * t ^ 2 ≤ ‖z - (a : ℂ)‖)
    (hD : a * t ^ 3 ≤ ‖saddleSpectralModelEigenvalue a z‖)
    (hY : ‖actualKapaevY 0 (-6 * (a : ℂ) ^ 2) - a‖ ≤ C / a ^ 4)
    (hH : ‖saddleSpectralDiscriminantError 0 a‖ ≤ C / a ^ 2) :
    let y := actualKapaevY 0 (-6 * (a : ℂ) ^ 2)
    let d := saddleSpectralModelEigenvalue a z
    let e := saddleSpectralDiscriminantError 0 a
    let S := 1 + e / d ^ 2
    (a / 4) * t ^ 2 ≤ ‖z - y‖ ∧ (1 / 2 : ℝ) ≤ S.re ∧ (1 / 2 : ℝ) ≤ ‖S‖ ∧
      (1 / 4 : ℝ) ≤ ‖saddleExactModeRelativeScale 0 a z‖ := by
  let y := actualKapaevY 0 (-6 * (a : ℂ) ^ 2)
  let d := saddleSpectralModelEigenvalue a z
  let e := saddleSpectralDiscriminantError 0 a
  let S := 1 + e / d ^ 2
  have ha₁ : 1 ≤ a := by linarith
  have ha₀ : 0 < a := by linarith
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have ha2 : 1 ≤ a ^ 2 := one_le_pow₀ ha₁
  have ha4 : 1 ≤ a ^ 4 := one_le_pow₀ ha₁
  have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht
  have ht3 : 1 ≤ t ^ 3 := one_le_pow₀ ht
  have hYA : ‖y - (a : ℂ)‖ ≤ (a / 4) * t ^ 2 := calc
    _ ≤ C / a ^ 4 := hY
    _ ≤ C := div_le_self hC ha4
    _ ≤ a / 4 := by linarith
    _ ≤ _ := le_mul_of_one_le_right (by positivity) ht2
  have hTriangle := norm_sub_le (z - y) ((a : ℂ) - y)
  have hTriangle' := norm_sub_le (z - (a : ℂ)) (y - a)
  rw [show z - y - ((a : ℂ) - y) = z - a by ring, norm_sub_rev (a : ℂ) y] at hTriangle
  rw [show z - (a : ℂ) - (y - a) = z - y by ring] at hTriangle'
  have hLower : (a / 4) * t ^ 2 ≤ ‖z - y‖ := by
    linarith only [hA, hYA, hTriangle,
      show a / 2 * t ^ 2 = 2 * (a / 4 * t ^ 2) by ring]
  have hUpper : ‖z - y‖ ≤ 2 * ‖z - (a : ℂ)‖ := by
    linarith only [hTriangle', hA, hYA,
      show a / 2 * t ^ 2 = 2 * (a / 4 * t ^ 2) by ring, norm_nonneg (z - (a : ℂ))]
  have hd' : a ≤ ‖d‖ := (le_mul_of_one_le_right ha₀.le ht3).trans hD
  have hE : ‖e / d ^ 2‖ ≤ (1 / 2 : ℝ) := by
    rw [norm_div, norm_pow]
    apply (div_le_iff₀ (sq_pos_of_pos (ha₀.trans_le hd'))).mpr
    have hNormD : a ^ 2 ≤ ‖d‖ ^ 2 := pow_le_pow_left₀ ha₀.le hd' 2
    have hC2 : C ≤ (1 / 2) * a ^ 2 := by nlinarith only [hCA, ha, mul_nonneg ha₀.le (sub_nonneg.mpr ha₁)]
    exact (hH.trans (div_le_self hC ha2)).trans
      (hC2.trans (mul_le_mul_of_nonneg_left hNormD (by norm_num)))
  have hRe : (1 / 2 : ℝ) ≤ S.re := by
    dsimp only [S]
    rw [add_re, one_re]
    have hN := re_le_norm (-(e / d ^ 2))
    rw [neg_re, norm_neg] at hN
    linarith only [hN, hE]
  have hNormS := hRe.trans (re_le_norm S)
  have hR : (1 / 2 : ℝ) ≤ ‖branchRoot S‖ := by
    have h := congrArg norm (branchRoot_sq S)
    rw [norm_pow] at h
    by_contra! hC'
    have hLt := pow_lt_pow_left₀ hC' (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    nlinarith only [hNormS, h, hLt]
  have hP : (1 / 2 : ℝ) ≤ ‖z - (a : ℂ)‖ / ‖z - y‖ := by
    apply (le_div_iff₀ ((by positivity : 0 < (a / 4) * t ^ 2).trans_le hLower)).mpr
    linarith only [hUpper]
  refine ⟨hLower, hRe, hNormS, ?_⟩
  change (1 / 4 : ℝ) ≤ ‖((z - (a : ℂ)) / (z - y)) * branchRoot S‖
  rw [norm_mul, norm_div]
  have h := mul_le_mul hP hR (by norm_num : (0 : ℝ) ≤ 1 / 2) (by positivity)
  norm_num at h ⊢
  exact h

/-- The joined original path meets those gap conditions uniformly at large physical scale. -/
theorem eventually_original_joined_tail_admissibility {Q θ R σ : ℝ}
    (hR : 24 ≤ R) (hSqrt : Q ≤ Real.sqrt R) (hσ : σ = 1 ∨ σ = -1) : ∀ᶠ a : ℝ in atTop,
    ∀ t : ℝ, 1 ≤ t →
      let z := saddleJoinedPath a Q θ R σ t
      let y := actualKapaevY 0 (-6 * (a : ℂ) ^ 2)
      let d := saddleSpectralModelEigenvalue a z
      let S := 1 + saddleSpectralDiscriminantError 0 a / d ^ 2
      (a / 4) * t ^ 2 ≤ ‖z - y‖ ∧ (1 / 2 : ℝ) ≤ S.re ∧ (1 / 2 : ℝ) ≤ ‖S‖ ∧
        (1 / 4 : ℝ) ≤ ‖saddleExactModeRelativeScale 0 a z‖ := by
  obtain ⟨C, hC, hRates⟩ := exists_actualSaddleSpectralData_uniform_rates
  filter_upwards [hRates, eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (4 * C)]
    with a hData ha hCA t ht
  have ha₀ : 0 < a := by linarith
  have hScale : 1 ≤ Real.sqrt (a / 2) := Real.one_le_sqrt.mpr (by linarith)
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hGap := saddleJoinedPath_spectral_gap (θ := θ) ha₀ hR hSqrt hσ ht
  have hLower : a * t ^ 3 ≤ a * Real.sqrt (a / 2) * t ^ 3 := by
    calc
      _ = (a * t ^ 3) * 1 := by rw [mul_one]
      _ ≤ (a * t ^ 3) * Real.sqrt (a / 2) := mul_le_mul_of_nonneg_left hScale (by positivity)
      _ = _ := by ring
  exact original_mode_tail_admissibility ha hC.le hCA ht
    (saddleJoinedPath_turning_gaps ha₀ hR hSqrt hσ ht).1 (hLower.trans hGap)
    hData.2.1 hData.2.2.2

end WP.Analysis.PainleveKapaevSaddleActual
