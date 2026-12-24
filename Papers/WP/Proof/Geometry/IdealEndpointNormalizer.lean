import Papers.WP.Proof.Geometry.ArbitraryTwoIdealTriangleArea

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set MeasureTheory
open WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.HyperbolicGaussBonnet

theorem idealColumn_image_normSq_pos (S : SL(2, ℝ)) (x y : ℝ) (hxy : 0 < x ^ 2 + y ^ 2) :
    0 < (S 0 0 * x + S 0 1 * y) ^ 2 + (S 1 0 * x + S 1 1 * y) ^ 2 := by
  have hd : S 0 0 * S 1 1 - S 0 1 * S 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using S.det_coe
  by_contra hn
  have hle := le_of_not_gt hn
  have h₀ : S 0 0 * x + S 0 1 * y = 0 := by
    nlinarith [sq_nonneg (S 1 0 * x + S 1 1 * y)]
  have h₁ : S 1 0 * x + S 1 1 * y = 0 := by
    nlinarith [sq_nonneg (S 0 0 * x + S 0 1 * y)]
  have hx : x = 0 := by linear_combination S 1 1 * h₀ - S 0 1 * h₁ - x * hd
  have hy : y = 0 := by linear_combination -(S 1 0) * h₀ + S 0 0 * h₁ - y * hd
  rw [hx, hy] at hxy
  norm_num at hxy

/-- The actual rational SL action agrees with applying its genuine matrix to the
real boundary column. This is proved from the unchanged Klein numerator/denominator. -/
theorem kleinAction_idealColumn (S : SL(2, ℝ)) (x y : ℝ) (hxy : 0 < x ^ 2 + y ^ 2) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (idealColumn x y) =
      idealColumn (S 0 0 * x + S 0 1 * y) (S 1 0 * x + S 1 1 * y) := by
  have ht := idealColumn_image_normSq_pos S x y hxy
  have hs (i j : Fin 2) : (Matrix.SpecialLinearGroup.mapGL ℝ S) i j = S i j := by
    change (algebraMap ℝ ℝ) (S i j) = S i j
    simp
  have hd : kleinActionDenom (Matrix.SpecialLinearGroup.mapGL ℝ S) (idealColumn x y) =
      2 * ((S 0 0 * x + S 0 1 * y) ^ 2 + (S 1 0 * x + S 1 1 * y) ^ 2) /
        (x ^ 2 + y ^ 2) := by
    simp only [kleinActionDenom, idealColumn, hs]
    field_simp
    ring
  unfold kleinAction fractionalAffine
  rw [hd]
  apply Complex.ext <;> simp only [kleinActionNumer, idealColumn,
    Complex.smul_re, Complex.smul_im, smul_eq_mul, hs] <;> field_simp <;> ring

theorem idealFrame_inverse_val (S : SL(2, ℝ)) :
    (S⁻¹).val = !![S 1 1, -(S 0 1); -(S 1 0), S 0 0] := by
  change Matrix.adjugate S.val = _
  simp [Matrix.adjugate_fin_two]

/-- The genuine inverse SL matrix sends both actual endpoint images back to0/infinity. -/
theorem slKlein_inverse_ideal_images (S : SL(2, ℝ)) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S⁻¹)
        (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I)) = -Complex.I ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S⁻¹)
        (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I) = Complex.I := by
  have hd : S 0 0 * S 1 1 - S 0 1 * S 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using S.det_coe
  have h₀ : 0 < S 0 1 ^ 2 + S 1 1 ^ 2 := by
    have h := (slKleinDenom_ideal_pos S).1
    rw [slKleinDenom_neg_I] at h
    linarith
  have h₁ : 0 < S 0 0 ^ 2 + S 1 0 ^ 2 := by
    have h := (slKleinDenom_ideal_pos S).2
    rw [slKleinDenom_I] at h
    linarith
  rw [slKlein_neg_I_eq_idealColumn, slKlein_I_eq_idealColumn,
    kleinAction_idealColumn S⁻¹ _ _ h₀, kleinAction_idealColumn S⁻¹ _ _ h₁]
  have inv00 : S⁻¹ 0 0 = S 1 1 := congrArg (fun M => M 0 0) (idealFrame_inverse_val S)
  have inv01 : S⁻¹ 0 1 = -(S 0 1) := congrArg (fun M => M 0 1) (idealFrame_inverse_val S)
  have inv10 : S⁻¹ 1 0 = -(S 1 0) := congrArg (fun M => M 1 0) (idealFrame_inverse_val S)
  have inv11 : S⁻¹ 1 1 = S 0 0 := congrArg (fun M => M 1 1) (idealFrame_inverse_val S)
  rw [inv00, inv01, inv10, inv11]
  have he₀ : S 1 1 * S 0 1 + -(S 0 1) * S 1 1 = 0 := by ring
  have he₁ : -(S 1 0) * S 0 1 + S 0 0 * S 1 1 = 1 := by nlinarith [hd]
  have he₂ : S 1 1 * S 0 0 + -(S 0 1) * S 1 0 = 1 := by nlinarith [hd]
  have he₃ : -(S 1 0) * S 0 0 + S 0 0 * S 1 0 = 0 := by ring
  rw [he₀, he₁, he₂, he₃]
  constructor <;> apply Complex.ext <;> norm_num [idealColumn]

/-- A true normalizing frame, not a frame-existence premise. Its inverse image region
and actual finite angle/area are supplied simultaneously on the original q and hull. -/
theorem exists_twoIdeal_normalizer_angle_area (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (q : ℍ) (hnd : orient u v (klein q) ≠ 0) :
    ∃ T : SL(2, ℝ), 0 < (T • q).re ∧
      ((kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) u = -Complex.I ∧
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) v = Complex.I) ∨
       (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) v = -Complex.I ∧
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) u = Complex.I)) ∧
      twoIdealFiniteTriangle u v q = slClosedTwoIdealTriangle T⁻¹ (T • q) ∧
      volume (twoIdealFiniteTriangle u v q) =
        ENNReal.ofReal (Real.pi - slTwoIdealInteriorAngle T⁻¹ (T • q)) := by
  obtain ⟨S, p, hp, hq, he, hregion, _, _, _, harea⟩ :=
    exists_twoIdealFiniteTriangle_angle_area u v hu hv q hnd
  have hback : S⁻¹ • q = p := by rw [← hq]; simp
  refine ⟨S⁻¹, by simpa only [hback] using hp, ?_, ?_, ?_⟩
  · have hi := slKlein_inverse_ideal_images S
    rcases he with he | he
    · exact Or.inl (by simpa only [he.1, he.2] using hi)
    · exact Or.inr (by simpa only [he.1, he.2] using hi)
  · simpa only [inv_inv, hback] using hregion
  · simpa only [inv_inv, hback] using harea

end WP.Geometry.HyperbolicGaussBonnet
