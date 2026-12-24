import Papers.WP.Proof.Analysis.Painleve.CCH.NativeParameterNormal

/-! Quantitative and analytic hypotheses of the actual rank-one normal system.
These local bounds give no all-solution sectorial asymptotic classification. -/
noncomputable section
namespace WP.Analysis.PainleveNativeParameter


lemma piNormal_denominator_norm_lower (q : ℂ) (hq : ‖q‖ ≤ 1) :
    (15 : ℝ) ≤ ‖(16 : ℂ) + q^2‖ := by
  have h := norm_add_le ((16 : ℂ) + q^2) (-q^2)
  have hs : ‖q‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg q) hq
  simp only [add_neg_cancel_right, norm_neg, norm_pow] at h
  norm_num at h
  linarith


lemma piNormal_four_norm_bounds (q : ℂ) (hq : ‖q‖ ≤ 1) :
    ‖(4 : ℂ) - q‖ ≤ 5 ∧ ‖(4 : ℂ) + q‖ ≤ 5 := by
  have hsub := norm_sub_le (4 : ℂ) q
  have hadd := norm_add_le (4 : ℂ) q
  norm_num at hsub hadd
  constructor <;> linarith


lemma piNormal_direction_norm_le (q : ℂ) (hq : ‖q‖ ≤ 1) :
    ‖![-((4 : ℂ)+q), 4-q]‖ ≤ 5 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)).mpr
  intro i
  fin_cases i
  · change ‖-((4 : ℂ)+q)‖ ≤ 5
    rw [norm_neg]
    exact (piNormal_four_norm_bounds q hq).2
  · simpa using (piNormal_four_norm_bounds q hq).1


lemma piNormal_linear_norm_le (q : ℂ) (y : Fin 2 → ℂ) (hq : ‖q‖ ≤ 1) :
    ‖(!![q-2, 4-q/2; -4-q/2, q+2]).mulVec y‖ ≤ 8 * ‖y‖ := by
  have hy0 := norm_le_pi_norm y (0 : Fin 2)
  have hy1 := norm_le_pi_norm y (1 : Fin 2)
  have hq2 : ‖q / (2 : ℂ)‖ ≤ 1 := by
    rw [norm_div]
    norm_num
    linarith
  have hqm : ‖q - (2 : ℂ)‖ ≤ 3 := by
    have h := norm_sub_le q (2 : ℂ)
    norm_num at h
    linarith
  have hqp : ‖q + (2 : ℂ)‖ ≤ 3 := by
    have h := norm_add_le q (2 : ℂ)
    norm_num at h
    linarith
  have hfm : ‖(4 : ℂ) - q/2‖ ≤ 5 := by
    have h := norm_sub_le (4 : ℂ) (q/2)
    norm_num at h
    linarith
  have hfn : ‖(-4 : ℂ) - q/2‖ ≤ 5 := by
    have h := norm_sub_le (-4 : ℂ) (q/2)
    norm_num at h
    linarith
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * ‖y‖)).mpr
  intro i
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    calc
      ‖(q-2)*y 0 + (4-q/2)*y 1‖
          ≤ ‖q-2‖*‖y 0‖ + ‖(4 : ℂ)-q/2‖*‖y 1‖ := by
            simpa only [norm_mul] using norm_add_le ((q-2)*y 0) ((4-q/2)*y 1)
      _ ≤ 3*‖y‖ + 5*‖y‖ := by gcongr
      _ = 8*‖y‖ := by ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    calc
      ‖(-4-q/2)*y 0 + (q+2)*y 1‖
          ≤ ‖(-4 : ℂ)-q/2‖*‖y 0‖ + ‖q+2‖*‖y 1‖ := by
            simpa only [norm_mul] using norm_add_le ((-4-q/2)*y 0) ((q+2)*y 1)
      _ ≤ 5*‖y‖ + 3*‖y‖ := by gcongr
      _ = 8*‖y‖ := by ring


lemma piNormal_quadratic_base_norm_le (q : ℂ) (y : Fin 2 → ℂ)
    (hq : ‖q‖ ≤ 1) :
    ‖((4 : ℂ)-q)*y 0 + (4+q)*y 1‖ ≤ 10 * ‖y‖ := by
  have hy0 := norm_le_pi_norm y (0 : Fin 2)
  have hy1 := norm_le_pi_norm y (1 : Fin 2)
  rcases piNormal_four_norm_bounds q hq with ⟨hm, hp⟩
  calc
    ‖((4 : ℂ)-q)*y 0 + (4+q)*y 1‖
        ≤ ‖(4 : ℂ)-q‖*‖y 0‖ + ‖(4 : ℂ)+q‖*‖y 1‖ := by
          simpa only [norm_mul] using
            norm_add_le (((4 : ℂ)-q)*y 0) ((4+q)*y 1)
    _ ≤ 5*‖y‖ + 5*‖y‖ := by gcongr
    _ = 10*‖y‖ := by ring


theorem piNormalF0_norm_le (q : ℂ) (hq : ‖q‖ ≤ 1) :
    ‖piNormalF0 q‖ ≤ 2 * ‖q‖^4 := by
  have hd := piNormal_denominator_norm_lower q hq
  have hv := piNormal_direction_norm_le q hq
  have hs : 0 ≤ (4 * (392/625 : ℝ) * ‖q‖^4) := by positivity
  calc
    ‖piNormalF0 q‖ =
        (4 * (392/625 : ℝ) * ‖q‖^4 / ‖(16 : ℂ)+q^2‖) *
          ‖![-((4 : ℂ)+q),4-q]‖ := by
      simp only [piNormalF0, norm_smul, norm_div, norm_mul, norm_pow]
      norm_num
    _ ≤ (4 * (392/625 : ℝ) * ‖q‖^4 / 15) * 5 := by
      exact mul_le_mul (div_le_div_of_nonneg_left hs (by norm_num) hd) hv
        (norm_nonneg _) (by positivity)
    _ ≤ 2 * ‖q‖^4 := by nlinarith [pow_nonneg (norm_nonneg q) 4]


theorem piNormalG_norm_le (q : ℂ) (y : Fin 2 → ℂ) (hq : ‖q‖ ≤ 1) :
    ‖piNormalG q y‖ ≤ ‖q‖^2 * ‖y‖ + 2 * ‖y‖^2 := by
  have hd := piNormal_denominator_norm_lower q hq
  have hv := piNormal_direction_norm_le q hq
  have hl := piNormal_linear_norm_le q y hq
  have hb := piNormal_quadratic_base_norm_le q y hq
  have hlin :
      ‖(q^2/(16+q^2)) • (!![q-2, 4-q/2; -4-q/2, q+2]).mulVec y‖
        ≤ ‖q‖^2 * ‖y‖ := by
    rw [norm_smul, norm_div, norm_pow]
    calc
      _ ≤ (‖q‖^2/15) * (8*‖y‖) :=
        mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hd) hl
          (norm_nonneg _) (by positivity)
      _ ≤ ‖q‖^2 * ‖y‖ := by nlinarith [mul_nonneg (sq_nonneg ‖q‖) (norm_nonneg y)]
  have hquad :
      ‖((((4-q)*y 0+(4+q)*y 1)^2/(32*(16+q^2))) : ℂ) • ![-(4+q), 4-q]‖
        ≤ 2 * ‖y‖^2 := by
    rw [norm_smul, norm_div, norm_pow, norm_mul]
    norm_num only [Complex.norm_ofNat]
    have hden : (480 : ℝ) ≤ 32 * ‖(16 : ℂ)+q^2‖ := by linarith
    calc
      _ ≤ ((10*‖y‖)^2/480) * 5 := by
        apply mul_le_mul _ hv (norm_nonneg _) (by positivity)
        exact div_le_div₀ (sq_nonneg _) (by gcongr) (by norm_num) hden
      _ ≤ 2 * ‖y‖^2 := by nlinarith [sq_nonneg ‖y‖]
  exact (norm_add_le _ _).trans (add_le_add hlin hquad)

end WP.Analysis.PainleveNativeParameter

noncomputable section
namespace WP.Analysis.PainleveNativeParameter


theorem piNormalF0_analyticAt : AnalyticAt ℂ piNormalF0 0 := by
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i <;> simp [piNormalF0]
  all_goals fun_prop (disch := norm_num)


theorem piNormalG_analyticAt :
    AnalyticAt ℂ (fun z : ℂ × (Fin 2 → ℂ) => piNormalG z.1 z.2) (0, 0) := by
  have hq : AnalyticAt ℂ (fun z : ℂ × (Fin 2 → ℂ) => z.1) (0, 0) :=
    (ContinuousLinearMap.fst ℂ ℂ (Fin 2 → ℂ)).analyticAt _
  have hy : ∀ i : Fin 2, AnalyticAt ℂ (fun z : ℂ × (Fin 2 → ℂ) => z.2 i) (0, 0) := by
    intro i
    exact ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℂ ℂ (Fin 2 → ℂ))).analyticAt _
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i <;> simp [piNormalG, dotProduct, Fin.sum_univ_two]
  all_goals fun_prop (disch := norm_num)

end WP.Analysis.PainleveNativeParameter
