import Papers.WP.Proof.Analysis.Painleve.GIKM.CircleCauchyPhysicalParameter
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleTurningDiskSeparation

/-! Exact separation of the original matching circle and the original saddle. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle PainleveCauchyActual

/-- The literal physical matching circle centered at the original simple turning point. -/
def kapaevMatchingCircle (a R : ℝ) (θ : AddCircle (1 : ℝ)) : ℂ :=
  circleCauchyPoint (-2 * (a : ℂ)) R θ

private lemma norm_circle_direction (θ : AddCircle (1 : ℝ)) : ‖fourier 1 θ‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

/-- The original saddle is separated from every angular point of the physical matching circle. -/
theorem kapaevMatchingCircle_saddle_distance {a R : ℝ} (ha : 0 < a) (hR₀ : 0 ≤ R) (hR : R ≤ a)
    (θ : AddCircle (1 : ℝ)) (q : ℝ) :
    (a / 2) * (1 + q ^ 2) ≤ ‖saddleContour a q - kapaevMatchingCircle a R θ‖ := by
  have hDir : (fourier 1 θ).re ≤ 1 := (Complex.re_le_norm _).trans_eq (norm_circle_direction θ)
  have hCircle : (kapaevMatchingCircle a R θ).re ≤ -a := by
    rw [kapaevMatchingCircle, circleCauchyPoint, add_re, re_ofReal_mul]
    have h := mul_le_mul_of_nonneg_left hDir hR₀
    norm_num [mul_re] at *
    linarith only [h, hR]
  have hD₁ := mul_le_mul_of_nonneg_left (saddleD_ge_one q) ha.le
  have hD₂ := mul_le_mul_of_nonneg_left (saddleD_ge_sq q) ha.le
  have hChord := Complex.re_le_norm (saddleContour a q - kapaevMatchingCircle a R θ)
  rw [sub_re, saddleContour_re] at hChord
  nlinarith only [hCircle, hD₁, hD₂, hChord, ha]

/-- The literal circle-to-saddle kernel, in normalized angular measure. -/
theorem norm_kapaevMatchingCircle_to_saddle_kernel_le {a R : ℝ} (ha : 0 < a)
    (hR₀ : 0 ≤ R) (hR : R ≤ a) (θ : AddCircle (1 : ℝ)) (q : ℝ) :
    ‖((R : ℂ) * fourier 1 θ) / (kapaevMatchingCircle a R θ - saddleContour a q)‖ ≤
      2 / (1 + q ^ 2) := by
  have hDen : 0 < 1 + q ^ 2 := by positivity
  have hDist := kapaevMatchingCircle_saddle_distance ha hR₀ hR θ q
  rw [norm_div, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hR₀,
    norm_circle_direction, mul_one, norm_sub_rev]
  calc
    _ ≤ a / ‖saddleContour a q - kapaevMatchingCircle a R θ‖ :=
      div_le_div_of_nonneg_right hR (norm_nonneg _)
    _ ≤ a / (a / 2 * (1 + q ^ 2)) := div_le_div_of_nonneg_left ha.le (by positivity) hDist
    _ = _ := by field_simp [ha.ne', hDen.ne']

/-- The literal reverse kernel on the original saddle parameter. -/
theorem norm_saddle_to_kapaevMatchingCircle_kernel_le {a R : ℝ} (ha : 0 < a)
    (hR₀ : 0 ≤ R) (hR : R ≤ a) (θ : AddCircle (1 : ℝ)) (q : ℝ) :
    ‖saddleContourDeriv a q / (saddleContour a q - kapaevMatchingCircle a R θ)‖ ≤
      360 / (1 + |q|) := by
  have hDen : 0 < 1 + q ^ 2 := by positivity
  have hDist := kapaevMatchingCircle_saddle_distance ha hR₀ hR θ q
  have hSquare : (1 + |q|) ^ 2 ≤ 2 * (1 + q ^ 2) := by
    nlinarith only [sq_nonneg (|q| - 1), sq_abs q]
  rw [norm_div]
  calc
    _ ≤ (90 * a * (1 + |q|)) / ‖saddleContour a q - kapaevMatchingCircle a R θ‖ :=
      div_le_div_of_nonneg_right (saddleContourDeriv_bound ha q) (norm_nonneg _)
    _ ≤ (90 * a * (1 + |q|)) / (a / 2 * (1 + q ^ 2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hDist
    _ = 180 * (1 + |q|) / (1 + q ^ 2) := by field_simp [ha.ne', hDen.ne']; norm_num
    _ ≤ _ := by
      apply (div_le_div_iff₀ hDen (by positivity)).mpr
      nlinarith only [hSquare]

end WP.Analysis.PainleveKapaevSaddleActual
