import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleModeTailAdmissibility
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleExactModeBounds
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleModeFrameEquation

/-! Quantitative original Volterra coefficients off the two turning points. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix PainleveInfinityActual PainleveKapaevActual

/-- Uniform decay of the diagonal terms and a separate inverse-distance off-diagonal bound. -/
theorem norm_originalSaddleModeResidual_le {a C t : ℝ} {z : ℂ}
    (ha : 2 ≤ a) (hC : 0 ≤ C) (hCA : 4 * C ≤ a) (ht : 1 ≤ t)
    (hA : (a / 2) * t ^ 2 ≤ ‖z - (a : ℂ)‖) (hB : (a / 2) * t ^ 2 ≤ ‖z + 2 * (a : ℂ)‖)
    (hD : a * t ^ 3 ≤ ‖saddleSpectralModelEigenvalue a z‖) (hz : z + 2 * (a : ℂ) ∈ slitPlane)
    (hY : ‖actualKapaevY 0 (-6 * (a : ℂ) ^ 2) - a‖ ≤ C / a ^ 4)
    (hV : ‖deriv (actualKapaevY 0) (-6 * (a : ℂ) ^ 2)‖ ≤ C / a)
    (hH : ‖saddleSpectralDiscriminantError 0 a‖ ≤ C / a ^ 2) (i j : Fin 2) :
    ‖originalSaddleModeResidual a z i j‖ ≤
      64 * C / (a ^ 3 * t ^ 3) + if i = j then 0 else (2 * a * t ^ 2)⁻¹ := by
  let x := -6 * (a : ℂ) ^ 2
  let y := actualKapaevY 0 x
  let v := deriv (actualKapaevY 0) x
  let d := saddleSpectralModelEigenvalue a z
  let e := saddleSpectralDiscriminantError 0 a
  let S := 1 + e / d ^ 2
  let p := saddleExactModeRelativeScale 0 a z
  let u := branchRoot (z + 2 * (a : ℂ))
  have ha₁ : 1 ≤ a := by linarith
  have ha₀ : 0 < a := by linarith
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hA₀ : 0 < (a / 2) * t ^ 2 := by positivity
  have hA' : z - a ≠ 0 := norm_pos_iff.mp (hA₀.trans_le hA)
  have hd : d ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < a * t ^ 3).trans_le hD)
  obtain ⟨hYlower, _, hS, hp⟩ := original_mode_tail_admissibility ha hC hCA ht hA hD hY hH
  have hy : z - y ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < (a / 4) * t ^ 2).trans_le hYlower)
  have hdlog : ‖deriv (saddleSpectralModelEigenvalue a) z / d‖ ≤ 3 / (a * t ^ 2) := by
    change ‖deriv (saddleSpectralModelEigenvalue a) z / saddleSpectralModelEigenvalue a z‖ ≤ _
    rw [saddleSpectralModel_deriv_div a hz hA']
    refine (norm_add_le _ _).trans ?_
    rw [norm_inv, norm_inv, norm_mul, Complex.norm_two]
    have hInv₁ := (inv_le_inv₀ (hA₀.trans_le hA) hA₀).mpr hA
    have h₂ : (0 : ℝ) < 2 := by norm_num
    have hInv₂ : (2 * ‖z + 2 * (a : ℂ)‖)⁻¹ ≤ (2 * ((a / 2) * t ^ 2))⁻¹ :=
      (inv_le_inv₀ (mul_pos h₂ (hA₀.trans_le hB)) (mul_pos h₂ hA₀)).mpr
        (mul_le_mul_of_nonneg_left hB h₂.le)
    refine (add_le_add hInv₁ hInv₂).trans_eq ?_
    field_simp [ha₀.ne', ht₀.ne']
    norm_num
  have hu : t ≤ ‖u‖ := by
    have hEq := congrArg norm (branchRoot_sq (z + 2 * (a : ℂ)))
    rw [norm_pow] at hEq
    change ‖u‖ ^ 2 = _ at hEq
    by_contra! h
    have hLt := pow_lt_pow_left₀ h (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    have hBound := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ a / 2 by linarith) (sq_nonneg t)
    rw [one_mul] at hBound
    linarith only [hEq, hLt, hB, hBound]
  have hScale : ‖saddleExactModeLogScaleDerivative 0 a z‖ ≤ 14 * C / (a ^ 3 * t ^ 4) := by
    have h := norm_saddleExactModeLogScaleDerivative_le 0 a hA' hy
    change ‖saddleExactModeLogScaleDerivative 0 a z‖ ≤
      ‖y - a‖ / (‖z - a‖ * ‖z - y‖) +
        ‖e‖ * ‖deriv (saddleSpectralModelEigenvalue a) z‖ / (‖d‖ ^ 3 * ‖S‖) at h
    have hRatio : ‖e‖ * ‖deriv (saddleSpectralModelEigenvalue a) z‖ / (‖d‖ ^ 3 * ‖S‖) =
        ‖e‖ * ‖deriv (saddleSpectralModelEigenvalue a) z / d‖ / (‖d‖ ^ 2 * ‖S‖) := by
      rw [norm_div]
      have hD₀ : ‖d‖ ≠ 0 := (norm_pos_iff.mpr hd).ne'
      have hS₀ : ‖S‖ ≠ 0 := (lt_of_lt_of_le (by norm_num) hS).ne'
      field_simp [hD₀, hS₀]
    rw [hRatio] at h
    have hsDen : ((a / 2) * t ^ 2) * ((a / 4) * t ^ 2) ≤ ‖z - a‖ * ‖z - y‖ := by gcongr
    have hdDen : (a * t ^ 3) ^ 2 * (1 / 2 : ℝ) ≤ ‖d‖ ^ 2 * ‖S‖ := by gcongr
    refine h.trans ?_
    calc
      _ ≤ (C / a ^ 4) / (((a / 2) * t ^ 2) * ((a / 4) * t ^ 2)) +
          (C / a ^ 2) * (3 / (a * t ^ 2)) / ((a * t ^ 3) ^ 2 * (1 / 2 : ℝ)) := by
        exact add_le_add
          (div_le_div₀ (by positivity) hY (by positivity) hsDen)
          (div_le_div₀ (by positivity)
            (mul_le_mul hH hdlog (norm_nonneg _) (by positivity)) (by positivity) hdDen)
      _ = 8 * C / (a ^ 6 * t ^ 4) + 6 * C / (a ^ 5 * t ^ 8) := by
        field_simp [ha₀.ne', ht₀.ne']
        ring
      _ ≤ 8 * C / (a ^ 3 * t ^ 4) + 6 * C / (a ^ 3 * t ^ 4) := by
        apply add_le_add <;> apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        · gcongr <;> norm_num
        · gcongr <;> norm_num
      _ = _ := by ring
  have hShear : ‖saddleExactModeLogShearDerivative 0 a z‖ ≤ 32 * C / (a ^ 3 * t ^ 4) := by
    rw [norm_saddleExactModeLogShearDerivative]
    change ‖v‖ / (2 * ‖z - y‖ ^ 2) / (‖p‖ * ‖u‖) ≤ _
    calc
      _ ≤ (C / a / (2 * ((a / 4) * t ^ 2) ^ 2)) / ((1 / 4 : ℝ) * t) := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
        · exact div_le_div₀ (by positivity) hV (by positivity) (by gcongr)
        · exact mul_le_mul hp hu ht₀.le (norm_nonneg _)
      _ = 32 * C / (a ^ 3 * t ^ 5) := by field_simp [ha₀.ne', ht₀.ne']; ring
      _ ≤ _ := by gcongr <;> norm_num
  have hSpec : ‖actualSaddleSpectralEigenvalue 0 a z - d‖ ≤ C / (a ^ 3 * t ^ 3) := by
    refine (norm_actualSaddleSpectralEigenvalue_sub_model_le 0 a z hd).trans ?_
    exact div_le_div₀ (by positivity) hH (by positivity) hD |>.trans_eq (by ring)
  have hInv : ‖(1 / (4 * (z + 2 * (a : ℂ))))‖ ≤ (2 * a * t ^ 2)⁻¹ := by
    rw [norm_div, norm_one, norm_mul]
    norm_num only [Complex.norm_ofNat]
    rw [one_div]
    have hw : 0 < ‖z + 2 * (a : ℂ)‖ := hA₀.trans_le hB
    apply (inv_le_inv₀ (by positivity : 0 < 4 * ‖z + 2 * (a : ℂ)‖)
      (by positivity : 0 < 2 * a * t ^ 2)).mpr
    have h := mul_le_mul_of_nonneg_left hB (show 0 ≤ (4 : ℝ) by norm_num)
    linarith only [h, show 4 * (a / 2 * t ^ 2) = 2 * a * t ^ 2 by ring]
  let P := saddleExactModeLogScaleDerivative 0 a z
  let Q := saddleExactModeLogShearDerivative 0 a z
  have hPlus : ‖(P + Q) / 2‖ ≤ 23 * C / (a ^ 3 * t ^ 3) := by
    rw [norm_div, Complex.norm_two]
    have h := norm_add_le P Q
    change ‖P‖ ≤ _ at hScale
    change ‖Q‖ ≤ _ at hShear
    have hDen : a ^ 3 * t ^ 3 ≤ a ^ 3 * t ^ 4 := by gcongr <;> norm_num
    have hM : 46 * C / (a ^ 3 * t ^ 4) ≤ 46 * C / (a ^ 3 * t ^ 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hDen
    have hSum : ‖P + Q‖ ≤ 46 * C / (a ^ 3 * t ^ 4) := by
      rw [show 46 * C / (a ^ 3 * t ^ 4) = 14 * C / (a ^ 3 * t ^ 4) + 32 * C / (a ^ 3 * t ^ 4) by ring]
      exact h.trans (add_le_add hScale hShear)
    linarith only [hSum.trans hM,
      show 46 * C / (a ^ 3 * t ^ 3) = 2 * (23 * C / (a ^ 3 * t ^ 3)) by ring]
  have hMinus : ‖(P - Q) / 2‖ ≤ 23 * C / (a ^ 3 * t ^ 3) := by
    calc
      _ = ‖(P + -Q) / 2‖ := by rw [sub_eq_add_neg]
      _ ≤ (‖P‖ + ‖Q‖) / 2 := by
        rw [norm_div, Complex.norm_two]
        exact div_le_div_of_nonneg_right (by rw [← norm_neg Q]; exact norm_add_le P (-Q)) (by norm_num)
      _ ≤ 23 * C / (a ^ 3 * t ^ 4) := by
        change ‖P‖ ≤ _ at hScale
        change ‖Q‖ ≤ _ at hShear
        have h := div_le_div_of_nonneg_right (add_le_add hScale hShear) (by norm_num : 0 ≤ (2 : ℝ))
        exact h.trans_eq (by ring)
      _ ≤ _ := by gcongr <;> norm_num
  have hWeak {B : ℝ} (hB : B ≤ 64) :
      B * C / (a ^ 3 * t ^ 3) ≤ 64 * C / (a ^ 3 * t ^ 3) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB hC) (by positivity)
  let b := 1 / (4 * (z + 2 * (a : ℂ)))
  let m := actualSaddleSpectralEigenvalue 0 a z - d
  have h₀₀ : originalSaddleModeResidual a z 0 0 = m - (P + Q) / 2 := by
    simp [originalSaddleModeResidual, saddleExactModeLogDerivative, sigma1, sigma3, d, m, P, Q]
  have h₀₁ : originalSaddleModeResidual a z 0 1 = -((P - Q) / 2 + b) := by
    simp [originalSaddleModeResidual, saddleExactModeLogDerivative, sigma1, sigma3, P, Q, b]
  have h₁₀ : originalSaddleModeResidual a z 1 0 = -((P + Q) / 2 + b) := by
    simp [originalSaddleModeResidual, saddleExactModeLogDerivative, sigma1, sigma3, P, Q, b]
  have h₁₁ : originalSaddleModeResidual a z 1 1 = -m - (P - Q) / 2 := by
    simp [originalSaddleModeResidual, saddleExactModeLogDerivative, sigma1, sigma3, d, m, P, Q]
  change ‖m‖ ≤ _ at hSpec
  change ‖b‖ ≤ _ at hInv
  fin_cases i <;> fin_cases j
  · change ‖originalSaddleModeResidual a z 0 0‖ ≤
      64 * C / (a ^ 3 * t ^ 3) + if (0 : Fin 2) = 0 then 0 else (2 * a * t ^ 2)⁻¹
    rw [h₀₀]
    rw [ite_eq_left rfl, add_zero]
    have h := norm_sub_le m ((P + Q) / 2)
    exact (h.trans (add_le_add hSpec hPlus)).trans
      (by convert hWeak (B := 24) (by norm_num) using 1 <;> ring)
  · change ‖originalSaddleModeResidual a z 0 1‖ ≤
      64 * C / (a ^ 3 * t ^ 3) + if (0 : Fin 2) = 1 then 0 else (2 * a * t ^ 2)⁻¹
    rw [h₀₁, norm_neg]
    rw [ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]
    have h := norm_add_le ((P - Q) / 2) b
    exact (h.trans (add_le_add hMinus hInv)).trans
      (add_le_add (hWeak (B := 23) (by norm_num)) le_rfl)
  · change ‖originalSaddleModeResidual a z 1 0‖ ≤
      64 * C / (a ^ 3 * t ^ 3) + if (1 : Fin 2) = 0 then 0 else (2 * a * t ^ 2)⁻¹
    rw [h₁₀, norm_neg]
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    have h := norm_add_le ((P + Q) / 2) b
    exact (h.trans (add_le_add hPlus hInv)).trans
      (add_le_add (hWeak (B := 23) (by norm_num)) le_rfl)
  · change ‖originalSaddleModeResidual a z 1 1‖ ≤
      64 * C / (a ^ 3 * t ^ 3) + if (1 : Fin 2) = 1 then 0 else (2 * a * t ^ 2)⁻¹
    rw [h₁₁]
    rw [ite_eq_left rfl, add_zero]
    have h := norm_sub_le (-m) ((P - Q) / 2)
    rw [norm_neg] at h
    exact (h.trans (add_le_add hSpec hMinus)).trans
      (by convert hWeak (B := 24) (by norm_num) using 1 <;> ring)

end WP.Analysis.PainleveKapaevSaddleActual
