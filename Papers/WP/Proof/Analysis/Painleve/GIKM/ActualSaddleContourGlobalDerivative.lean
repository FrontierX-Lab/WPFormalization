import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleContourGlobalChord

/-! A global derivative bound for the actual saddle Cauchy remainder. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Set
open scoped ComplexConjugate

private def saddleRatio (q : ℝ) : ℝ :=
  ((2 / 3 : ℝ) + (8 / 5 : ℝ) * q ^ 2) / saddleD q

private def saddleRatioDeriv (q : ℝ) : ℝ :=
  ((16 / 5 : ℝ) * q) / saddleD q -
    saddleRatio q * (q * ((8 / 3 : ℝ) + (32 / 5 : ℝ) * q ^ 2) / saddleD q / saddleD q)

private def saddlePSecond (q : ℝ) : ℝ :=
  (1 + saddleRatio q + q * saddleRatioDeriv q - saddlePDeriv q ^ 2) / saddleP q

private lemma saddleRatio_hasDerivAt (q : ℝ) : HasDerivAt saddleRatio (saddleRatioDeriv q) q := by
  have hD : saddleD q ≠ 0 := (by linarith [saddleD_ge_one q] : 0 < saddleD q).ne'
  have hn := (((hasDerivAt_id q).pow 2).const_mul (8 / 5 : ℝ)).const_add (2 / 3)
  apply (hn.div (saddleD_hasDerivAt q) hD).congr_deriv
  simp only [id_eq, Pi.pow_apply, saddleRatioDeriv, saddleRatio]
  field_simp [hD]
  ring

private lemma saddlePDeriv_hasDerivAt (q : ℝ) : HasDerivAt saddlePDeriv (saddlePSecond q) q := by
  have hP : saddleP q ≠ 0 := (by linarith [saddleP_ge_one q] : 0 < saddleP q).ne'
  have h := ((hasDerivAt_id q).mul ((saddleRatio_hasDerivAt q).const_add 1)).div
    (saddleP_hasDerivAt q) hP
  have he : saddlePDeriv q = q * (1 + saddleRatio q) / saddleP q := rfl
  apply h.congr_deriv
  simp only [id_eq, Pi.mul_apply, saddlePSecond]
  rw [he]
  field_simp [hP]

private lemma saddleRatio_bounds (q : ℝ) : 0 ≤ saddleRatio q ∧ saddleRatio q ≤ 3 := by
  have hD : 0 < saddleD q := by linarith [saddleD_ge_one q]
  refine ⟨by unfold saddleRatio; positivity, ?_⟩
  unfold saddleRatio
  apply (div_le_iff₀ hD).mpr
  linarith [saddleD_ge_one q, saddleD_ge_sq q]

private lemma saddlePDeriv_abs_le (q : ℝ) : |saddlePDeriv q| ≤ 4 := by
  have hP : 0 < saddleP q := by linarith [saddleP_ge_one q]
  obtain ⟨hR₀, hR₁⟩ := saddleRatio_bounds q
  change |q * (1 + saddleRatio q) / saddleP q| ≤ 4
  rw [abs_div, abs_mul, abs_of_pos hP, abs_of_nonneg (by linarith : 0 ≤ 1 + saddleRatio q)]
  apply (div_le_iff₀ hP).mpr
  calc
    _ ≤ saddleP q * (1 + saddleRatio q) :=
      mul_le_mul_of_nonneg_right (abs_le_saddleP q) (by linarith)
    _ ≤ saddleP q * 4 := mul_le_mul_of_nonneg_left (by linarith) hP.le
    _ = _ := mul_comm _ _

private lemma q_saddleRatioDeriv_abs_le (q : ℝ) : |q * saddleRatioDeriv q| ≤ 34 := by
  let u := q ^ 2 / saddleD q
  let v := (saddleD q)⁻¹
  have hD : 0 < saddleD q := by linarith [saddleD_ge_one q]
  have hu₀ : 0 ≤ u := div_nonneg (sq_nonneg _) hD.le
  have hu₁ : u ≤ 1 := (div_le_iff₀ hD).mpr (by simpa using saddleD_ge_sq q)
  have hv₀ : 0 ≤ v := inv_nonneg.mpr hD.le
  have hv₁ : v ≤ 1 := by
    change (saddleD q)⁻¹ ≤ 1
    exact inv_le_one_of_one_le₀ (saddleD_ge_one q)
  have he : q * saddleRatioDeriv q =
      (16 / 5 : ℝ) * u - saddleRatio q * (u * ((8 / 3 : ℝ) * v + (32 / 5 : ℝ) * u)) := by
    dsimp only [saddleRatioDeriv, u, v]
    field_simp [hD.ne']
  have hx₀ : 0 ≤ u * ((8 / 3 : ℝ) * v + (32 / 5 : ℝ) * u) := by positivity
  have hx₁ : u * ((8 / 3 : ℝ) * v + (32 / 5 : ℝ) * u) ≤ 10 := calc
    _ ≤ 1 * ((8 / 3 : ℝ) * v + (32 / 5 : ℝ) * u) :=
      mul_le_mul_of_nonneg_right hu₁ (by positivity)
    _ ≤ _ := by linarith
  obtain ⟨hR₀, hR₁⟩ := saddleRatio_bounds q
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ (16 / 5 : ℝ) * u),
    abs_of_nonneg (mul_nonneg hR₀ hx₀)]
  have hProd := mul_le_mul hR₁ hx₁ hx₀ (by norm_num : 0 ≤ (3 : ℝ))
  linarith

private lemma saddleP_mul_second_abs_le (q : ℝ) : |saddleP q * saddlePSecond q| ≤ 54 := by
  have hP : saddleP q ≠ 0 := (by linarith [saddleP_ge_one q] : 0 < saddleP q).ne'
  have he : saddleP q * saddlePSecond q =
      1 + saddleRatio q + q * saddleRatioDeriv q - saddlePDeriv q ^ 2 := by
    unfold saddlePSecond
    field_simp [hP]
  rw [he]
  have hR := saddleRatio_bounds q
  have hPd := pow_le_pow_left₀ (abs_nonneg _) (saddlePDeriv_abs_le q) (2 : ℕ)
  rw [sq_abs] at hPd
  have hQ := abs_le.mp (q_saddleRatioDeriv_abs_le q)
  exact abs_le.mpr
    ⟨by linarith [sq_nonneg (saddlePDeriv q)], by linarith [sq_nonneg (saddlePDeriv q)]⟩

private def saddleContourSecond (a q : ℝ) : ℂ :=
  6 * (a : ℂ) * ((((saddlePDeriv q : ℂ) - I) ^ 2) + saddleV q * (saddlePSecond q : ℂ))

private lemma saddleContourDeriv_hasDerivAt (a q : ℝ) :
    HasDerivAt (saddleContourDeriv a) (saddleContourSecond a q) q := by
  have hp := (saddlePDeriv_hasDerivAt q).ofReal_comp.sub_const I
  have he : saddleContourDeriv a =
      fun y => 6 * (a : ℂ) * (saddleV * fun x => (saddlePDeriv x : ℂ) - I) y := by
    funext y
    simp only [saddleContourDeriv, Pi.mul_apply, mul_assoc]
  rw [he]
  apply (((saddleV_hasDerivAt q).mul hp).const_mul (6 * (a : ℂ))).congr_deriv
  unfold saddleContourSecond
  ring

private lemma norm_saddleContourSecond_le {a : ℝ} (ha : 0 ≤ a) (q : ℝ) :
    ‖saddleContourSecond a q‖ ≤ 800 * a := by
  have hAway : ‖(saddlePDeriv q : ℂ) - I‖ ≤ 5 := by
    apply (norm_sub_le _ _).trans
    rw [norm_real, Real.norm_eq_abs, norm_I]
    linarith [saddlePDeriv_abs_le q]
  have hSq : ‖((saddlePDeriv q : ℂ) - I) ^ 2‖ ≤ 25 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hAway 2).trans_eq (by norm_num)
  have hP : 0 ≤ saddleP q := by linarith [saddleP_ge_one q]
  have hV : ‖saddleV q‖ ≤ 2 * saddleP q := by
    unfold saddleV
    apply (norm_sub_le _ _).trans
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hP]
    linarith [abs_le_saddleP q]
  have hSecond : ‖saddleV q * (saddlePSecond q : ℂ)‖ ≤ 108 := by
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_right hV (abs_nonneg _)).trans
    rw [mul_assoc, ← abs_of_nonneg hP, ← abs_mul]
    linarith [saddleP_mul_second_abs_le q]
  unfold saddleContourSecond
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  have hCoeff : ‖(6 : ℂ)‖ = 6 := by norm_num
  rw [hCoeff]
  calc
    _ ≤ (6 * a) * (25 + 108) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hSq hSecond)) (by positivity)
    _ ≤ _ := by linarith

/-- The derivative of the literal saddle contour is globally Lipschitz in
its original parameter, at the scale of the true deformation parameter. -/
theorem norm_saddleContourDeriv_sub_le {a : ℝ} (ha : 0 ≤ a) (s t : ℝ) :
    ‖saddleContourDeriv a s - saddleContourDeriv a t‖ ≤ (800 * a) * |s - t| := by
  have hF (q : ℝ) (_ : q ∈ (univ : Set ℝ)) :
      HasDerivWithinAt (saddleContourDeriv a) (saddleContourSecond a q) univ q :=
    (saddleContourDeriv_hasDerivAt a q).hasDerivWithinAt
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hF (fun q _ => norm_saddleContourSecond_le ha q) (mem_univ t) (mem_univ s)
  simpa only [Real.norm_eq_abs] using h

lemma continuous_saddleContourDeriv (a : ℝ) : Continuous (saddleContourDeriv a) :=
  continuous_iff_continuousAt.mpr fun q => (saddleContourDeriv_hasDerivAt a q).continuousAt

end WP.Analysis.PainleveKapaevSaddleActual
