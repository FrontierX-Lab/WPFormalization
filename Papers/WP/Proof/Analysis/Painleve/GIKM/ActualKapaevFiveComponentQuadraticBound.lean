import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentSolve

/-! All five physical residuals admit a common inverse-square bound. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Set Matrix PainleveKapaevActual PainleveCauchyActual
open scoped NNReal Matrix.Norms.Elementwise

private lemma norm_kapaevVariableSaddleResidualEntry_quadratic_le {a : ℝ} (ha : 1 ≤ a)
    (σ : ℂ) (i j : Fin 2) (q : ℝ) :
    ‖kapaevVariableSaddleResidualEntry a σ i j q‖ ≤ 9 * ‖σ‖ / a ^ 2 := by
  have hA := zero_lt_one.trans_le ha
  have hOne : a ≤ saddleScale a := by
    have hSq : a ≤ a ^ 2 := by nlinarith only [ha, mul_nonneg hA.le (sub_nonneg.mpr ha)]
    exact hSq.trans (by
      unfold saddleScale
      exact le_mul_of_one_le_right (sq_nonneg a) (Real.one_le_sqrt.mpr (by linarith only [ha])))
  have hPos : 0 < (8 / 5 : ℝ) * saddleScale a := by positivity [saddleScale_pos hA]
  have hExp : a ≤ Real.exp ((8 / 5 : ℝ) * saddleScale a) :=
    (show a ≤ (8 / 5 : ℝ) * saddleScale a + 1 by
      linarith only [hOne, saddleScale_pos hA]).trans (Real.add_one_le_exp _)
  have hInv : Real.exp (-(24 / 5 : ℝ) * saddleScale a) ≤ (a ^ 3)⁻¹ := by
    have hB := inv_anti₀ (pow_pos hA 3) (pow_le_pow_left₀ hA.le hExp 3)
    rw [← Real.exp_nat_mul, ← Real.exp_neg] at hB
    convert hB using 2
    push_cast
    ring
  have hE := norm_kapaevSaddleHalfPhase_one_add_abs_le ha q
  have hM := (Matrix.norm_entry_le_entrywise_sup_norm (kapaevVariableSaddleMatrix a q)
    (i := i) (j := j)).trans (norm_kapaevVariableSaddleMatrix_le ha q)
  rw [kapaevVariableSaddleResidualEntry, norm_mul, norm_mul, norm_div, Complex.norm_two]
  calc
    _ ≤ (‖σ‖ / 2 * (9 * a * (1 + |q|))) * ‖kapaevSaddleHalfPhase a q‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by positivity)) (norm_nonneg _)
    _ = (‖σ‖ / 2 * (9 * a)) * ((1 + |q|) * ‖kapaevSaddleHalfPhase a q‖) := by ring
    _ ≤ (‖σ‖ / 2 * (9 * a)) * (2 * Real.exp (-(24 / 5 : ℝ) * saddleScale a)) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ ≤ (‖σ‖ / 2 * (9 * a)) * (2 * (a ^ 3)⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hInv (by norm_num)) (by positivity)
    _ = _ := by field_simp [hA.ne']

theorem norm_kapaevSplitSaddleResidualDensity_quadratic_le {a : ℝ} (ha : 1 ≤ a)
    (σ : ℂ) (i j : Fin 2) :
    ∀ᵐ q ∂(volume : Measure ℝ), ‖kapaevSplitSaddleResidualDensity ha σ i j q‖ ≤
      9 * (‖σ‖ + ‖σ - I‖) / a ^ 2 := by
  filter_upwards [kapaevSplitSaddleResidualDensity_ae ha σ i j] with q hq
  rw [hq]
  apply (norm_kapaevVariableSaddleResidualEntry_quadratic_le ha _ i j q).trans
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (sq_nonneg _)
  split
  · exact le_add_of_nonneg_left (norm_nonneg _)
  · exact le_add_of_nonneg_right (norm_nonneg _)

private lemma exteriorResidual_inverse_square_bound {a ε ρ C : ℝ}
    (h : KapaevMixedContourScale a ρ) (he : ε ^ 2 = 1) (σ : ℂ) (D : Mat2) (hC : 0 ≤ C)
    (hE : ∀ (i j : Fin 2), ∀ s > 0,
      ‖kapaevExteriorResidualEntry a ε ρ σ D i j s‖ ≤
        C * Real.exp (-4 * a) * Real.exp (-(1 / 5 : ℝ) * s)) (i j : Fin 2) :
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      ‖kapaevExteriorResidualDensity h.large he h.positiveRadius h.physicalRadius σ D i j s‖ ≤
        C / a ^ 2 := by
  have ha := h.positiveScale
  have hExp : a ≤ Real.exp (2 * a) :=
    (by linarith only [ha] : a ≤ 2 * a + 1).trans (Real.add_one_le_exp _)
  have hI : Real.exp (-4 * a) ≤ (a ^ 2)⁻¹ := by
    have hB := inv_anti₀ (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hExp 2)
    rw [← Real.exp_nat_mul, ← Real.exp_neg] at hB
    convert hB using 2
    push_cast
    ring
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi,
    kapaevExteriorResidualDensity_ae h.large he h.positiveRadius h.physicalRadius σ D i j]
    with s hs hr
  have hs₀ : 0 < s := hs
  rw [hr]
  calc
    _ ≤ C * Real.exp (-4 * a) * Real.exp (-(1 / 5 : ℝ) * s) := hE i j s hs₀
    _ ≤ C * Real.exp (-4 * a) := mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by linarith only [hs₀]))
    _ ≤ _ := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hI hC

/-- The exact full-contour residuals are uniformly O(a⁻²) at each fixed positive matching radius. -/
theorem exists_kapaevFiveComponentResidualDensity_quadratic_bound {ρ : ℝ}
    (hρ : 0 < ρ) (σ : ℂ) :
    ∃ (C : ℝ) (hC : 0 ≤ C), ∀ {a : ℝ} (h : KapaevMixedContourScale a ρ) (i j : Fin 2),
      KapaevFiveComponentJumpBound (kapaevFiveComponentResidualDensity h σ i j)
        ⟨C / a ^ 2, div_nonneg hC (sq_nonneg _)⟩ := by
  let D := kapaevExteriorStokesResidual I
  obtain ⟨C, hC, hCirc⟩ := exists_norm_kapaevStraightCircleResidualEntry_scale_radius_le
  obtain ⟨E, hE, hExt⟩ := exists_norm_kapaevExteriorResidualEntry_le 0 D
  let S := 9 * (‖σ‖ + ‖σ - I‖)
  let R := max (C / ρ) (max E (max S (10125 / 1024 : ℝ)))
  have hR : 0 ≤ R := (div_nonneg hC hρ.le).trans (le_max_left _ _)
  refine ⟨R, hR, ?_⟩
  intro a h i j
  have hA := h.positiveScale
  let q : ℝ≥0 := ⟨R / a ^ 2, div_nonneg hR (sq_nonneg _)⟩
  have hLe {c : ℝ} (hc : c ≤ R) : c / a ^ 2 ≤ (q : ℝ) :=
    div_le_div_of_nonneg_right hc (sq_nonneg _)
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · filter_upwards [kapaevStraightCircleResidualDensity_ae h i j, hCirc h i j] with θ hθ hB
    change ‖kapaevStraightCircleResidualDensity h i j θ‖ ≤ q
    rw [hθ]
    refine hB.trans (le_trans ?_ (hLe (le_max_left _ _)))
    rw [show a * (a * ρ) = ρ * a ^ 2 by ring, ← div_div]
  · exact (exteriorResidual_inverse_square_bound h (ε := 1) (by norm_num) 0 D hE
      (hExt h.large (by norm_num) hρ h.physicalRadius) i j).mono
      fun _ ht => ht.trans (hLe ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (exteriorResidual_inverse_square_bound h (ε := -1) (by norm_num) 0 D hE
      (hExt h.large (by norm_num) hρ h.physicalRadius) i j).mono
      fun _ ht => ht.trans (hLe ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (norm_kapaevSplitSaddleResidualDensity_quadratic_le h.large σ i j).mono
      fun _ ht => ht.trans (hLe ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  · filter_upwards [kapaevPositiveAiryTailResidualDensity_ae h i j,
      ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := 0) (b := 3 - ρ))]
      with s hs ht
    change ‖kapaevPositiveAiryTailResidualDensity h i j s‖ ≤ q
    rw [hs]
    exact (norm_kapaevPositiveAiryTailResidualEntry_quadratic_le h i j ht).trans
      (hLe ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))

end WP.Analysis.PainleveKapaevSaddleActual
