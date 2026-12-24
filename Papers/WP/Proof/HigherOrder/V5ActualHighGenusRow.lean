import Papers.WP.Proof.HigherOrder.V5ActualKdVTailRow

/-! The true KdV genus stage combines the current profile, strict lower
scalar products, and actual linear omitted topology. No genus row is assumed. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma three_term_scalar_error_abs_bound (x y z : ℝ) :
    |x - 3 * y - (3 / 2) * z| ≤ |x| + 3 * |y| + (3 / 2) * |z| := by
  calc
    _ ≤ |x - 3 * y| + |(3 / 2) * z| := abs_sub _ _
    _ ≤ (|x| + |3 * y|) + |(3 / 2) * z| := add_le_add (abs_sub _ _) le_rfl
    _ = _ := by rw [abs_mul, abs_mul]; norm_num

lemma actual_high_genus_small_exponential_row
    (P : PsiTheory) (σ₀ σ₁ A : ℝ) (hσ₀ : 0 < σ₀) (hσσ : σ₀ ≤ σ₁)
    (hA : 0 < A) (hgap : σ₁ + A < Real.log mergerKernelRadius) :
    ∃ D B M₀ δ₀ : ℝ, 0 < D ∧ 2 ≤ B ∧ 2 ≤ M₀ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧
      ∀ M : ℝ, M₀ ≤ M → ∀ L : ℕ, 2 ≤ L → ∀ E : ℕ → ℝ, (∀ q, 0 ≤ E q) →
      (∀ q : ℕ, 1 ≤ q → q < L → ∀ st : Fin 4, ExponentialRemainderStage P M A σ₁ st q (E q)) →
      ∀ H : ℝ, 0 ≤ H → ExponentialProfileRemainderBound P M A σ₁ L H →
      ∀ a : ℝ, 0 < a → a ≤ A → ∀ g p : ℕ, 2 ≤ p → Stable g p → 1 ≤ complexity g p →
      exponentialOrderScale M a p L / (complexity g p : ℝ) < δ₀ → ∀ Y ∈ Icc (0 : ℝ) y₀,
      |genusCorrection P g p Y - truncationValue (formalGenus P Y p) L (1 / (complexity g p : ℝ))| ≤
        D * (H + (∑ k ∈ Finset.range L, if 1 ≤ k then B ^ k * E (L - k) else 0) + B ^ L) *
          exponentialOrderScale M a p L ^ L / (complexity g p : ℝ) ^ L := by
  obtain ⟨Bl, Ml, hBl, hMl, hlow⟩ := actual_kdv_low_exponential_row P σ₀ σ₁ A hσ₀ hσσ hA hgap
  obtain ⟨Ct, Bt, δ, hCt, hBt, hδ, hδ2, htail⟩ := actual_kdv_tail_linear_forcing P A
  let D := Real.exp (σ₁ + A) + 3 + (3 / 2) * Ct
  let B := max Bl Bt
  let M₀ := max Ml (2 * A)
  refine ⟨D, B, M₀, δ, by dsimp [D]; positivity, hBl.trans (le_max_left _ _), hMl.trans (le_max_left _ _), hδ, hδ2, ?_⟩
  intro M hM L hL E hE hprev H hH hprofile a ha haA g p hp hs hh hsmall Y hY
  have hMlM : Ml ≤ M := (le_max_left _ _).trans hM
  have hAM : 2 * A ≤ M := (le_max_right _ _).trans hM
  have hM2 : 2 ≤ M := hMl.trans hMlM
  have hM0 : 0 ≤ M := by linarith
  let Z := exponentialOrderScale M a p L
  let h : ℝ := complexity g p
  let V := ∑ k ∈ Finset.range L, if 1 ≤ k then B ^ k * E (L - k) else 0
  have hZ0 : 0 ≤ Z := exponentialOrderScale_nonneg hM0 ha _ _
  have hh0 : 0 < h := by dsimp [h]; exact_mod_cast (show 0 < complexity g p by omega)
  have hV : 0 ≤ V := by
    apply Finset.sum_nonneg
    intro k hk
    split_ifs
    · exact mul_nonneg (by dsimp [B]; positivity) (hE _)
    · exact le_rfl
  have hsmall2 : Z / h < 1 / 2 := hsmall.trans_le hδ2
  have hg := linear_weight_parent_genus_large g p L M A a hAM ha haA hh hsmall2
  have hLoss : 2 * L ≤ complexity g p := by unfold complexity; omega
  have hlen : (1 :: List.replicate (p - 1) 0).length = p := by simp; omega
  have hpr := hprofile a ha haA g (1 :: List.replicate (p - 1) 0) (by simp)
    (by rwa [hlen]) (by rwa [hlen]) Y hY
  simp only [hlen, List.sum_cons, List.sum_replicate, nsmul_zero, add_zero, Nat.cast_one, mul_one] at hpr
  have hpr' : |profile P g (1 :: List.replicate (p - 1) 0) Y -
      truncationValue (formalProfile P Y (1 :: List.replicate (p - 1) 0)) L (1 / h)| ≤
      Real.exp (σ₁ + A) * H * Z ^ L / h ^ L := by
    have he := Real.exp_le_exp.mpr (show σ₁ + a ≤ σ₁ + A by linarith)
    exact hpr.trans ((mul_le_mul_of_nonneg_left he (show 0 ≤ H * Z ^ L / h ^ L by positivity)).trans_eq (by ring))
  have hl := hlow M hMlM a ha haA L hL E hE hprev g p hp hs hh hsmall2 Y hY
  have hconv : (∑ k ∈ Finset.range L, if 1 ≤ k then Bl ^ k * E (L - k) else 0) + Bl ^ L ≤ V + B ^ L := by
    apply add_le_add _ (pow_le_pow_left₀ (by linarith) (le_max_left Bl Bt) L)
    apply Finset.sum_le_sum
    intro k hk
    split_ifs
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (le_max_left Bl Bt) k) (hE _)
    · exact le_rfl
  have hl' := hl.trans (mul_le_mul_of_nonneg_left hconv (show 0 ≤ Z ^ L / h ^ L by positivity))
  have ht := (htail M hM2 hAM a ha haA g p L hp hs hh hL hsmall Y hY).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBt.le (le_max_right Bl Bt) L) hCt.le) (pow_nonneg hZ0 L)) (by positivity))
  rw [actual_genus_kdv_remainder_pairing P g p L (by omega) hp (by omega) (by omega) hLoss Y hY (1 / h)]
  have htri := three_term_scalar_error_abs_bound
    (profile P g (1 :: List.replicate (p - 1) 0) Y - truncationValue (formalProfile P Y (1 :: List.replicate (p - 1) 0)) L (1 / h))
    (kdvActualLowMass P g p L Y - truncationValue (kdvFormalLowSeries P Y p L) L (1 / h)) (markedSplitLossTail P g p 2 L Y)
  have hb := htri.trans (add_le_add (add_le_add hpr' (mul_le_mul_of_nonneg_left hl' (by norm_num : (0 : ℝ) ≤ 3)))
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 3 / 2)))
  apply hb.trans
  have hD1 : Real.exp (σ₁ + A) ≤ D := by dsimp [D]; linarith
  have hD2 : (3 : ℝ) ≤ D := by dsimp [D]; linarith [Real.exp_pos (σ₁ + A)]
  have hD3 : 3 + (3 / 2) * Ct ≤ D := by dsimp [D]; linarith [Real.exp_pos (σ₁ + A)]
  have he := add_le_add (add_le_add (mul_le_mul_of_nonneg_right hD1 hH) (mul_le_mul_of_nonneg_right hD2 hV))
    (mul_le_mul_of_nonneg_right hD3 (show 0 ≤ B ^ L by dsimp [B]; positivity))
  convert mul_le_mul_of_nonneg_right he (show 0 ≤ Z ^ L / h ^ L by positivity) using 1 <;> dsimp [V] <;> ring

#print axioms actual_high_genus_small_exponential_row
end WP.HigherOrder.V5
