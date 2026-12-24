import Papers.WP.Proof.HigherOrder.V5SelectedLargeDegreeRow
import Papers.WP.Proof.HigherOrder.V5SelectedLargeWeightRow
import Papers.WP.Proof.HigherOrder.PreviousOrderConvolution
import Papers.WP.Proof.HigherOrder.GlobalScalarRemainderRows

/-! The full actual profile row: the three proved actual source paths are
assembled with true large-weight and large/invalid-degree forcing. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma global_profile_exponential_stage
    (P : PsiTheory) (σ₀ σ₁ A : ℝ) (hσ₀ : 0 < σ₀) (hσσ : σ₀ < σ₁)
    (hA : 0 < A) (hgap : σ₁ + A < Real.log mergerKernelRadius) :
    ∃ D B M₀ : ℝ, 0 < D ∧ 2 ≤ B ∧ 2 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      ∀ L : ℕ, 2 ≤ L → ∀ E : ℕ → ℝ, (∀ q, 0 ≤ E q) →
      (∀ q : ℕ, 1 ≤ q → q < L → ∀ st : Fin 4, ExponentialRemainderStage P M A σ₁ st q (E q)) →
      ExponentialRemainderStage P M A σ₁ 0 L
        (D * ((∑ k ∈ Finset.Icc 1 L, B ^ k * E (L - k)) + B ^ L)) := by
  obtain ⟨Dl, Bl, Ml, hDl, hBl, hMl, hlinear⟩ := actual_linear_coordinate_exponential_row P σ₀ σ₁ A hσ₀ hσσ.le hA hgap
  obtain ⟨Ds, Bs, Ms, δs, hDs, hBs, hMs, hδs, hδs2, hsep⟩ := actual_separating_coordinate_exponential_row P σ₀ σ₁ A hσ₀ hσσ.le hA hgap
  obtain ⟨Cd, Bd, Md, δd, hCd, hBd, hMd, hδd, hdegree⟩ := selected_actual_large_degree_exponential P σ₀ σ₁ A hσ₀ hσσ (by linarith) hA
  let δ := min δs δd
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ2 : δ ≤ 1 / 2 := (min_le_left _ _).trans hδs2
  obtain ⟨Cw, Bw, Mw, hCw, hBw, hMw, hweight⟩ := selected_actual_large_weight_exponential P σ₀ σ₁ A δ hσ₀ hσσ.le hA (by linarith) hδ
  let B := max Bl (max Bs (max Bd Bw))
  let D := 3 * Dl + Ds + Cd + Cw
  let M₀ := max (max Ml Ms) (max Md (max Mw (2 * A)))
  have hB : 2 ≤ B := hBl.trans (le_max_left _ _)
  have hBlB : Bl ≤ B := le_max_left _ _
  have hBsB : Bs ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBdB : Bd ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hBwB : Bw ≤ B := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨D, B, M₀, by dsimp [D]; positivity, hB, hMl.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro M hM L hL E hE hprev
  have hMlM : Ml ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans hM
  have hMsM : Ms ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have hMdM : Md ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hMwM : Mw ≤ M := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hM
  have hAM : 2 * A ≤ M := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hM
  have hM0 : 0 ≤ M := by linarith [hMl.trans hMlM]
  change ExponentialProfileRemainderBound P M A σ₁ L _
  intro a ha haA g d hd hs hh Y hY
  let Z := exponentialOrderScale M a d.length L
  let h : ℝ := complexity g d.length
  let V := ∑ k ∈ Finset.Icc 1 L, B ^ k * E (L - k)
  let F := Z ^ L / h ^ L * Real.exp ((σ₁ + a) * d.sum)
  have hZ0 : 0 ≤ Z := exponentialOrderScale_nonneg hM0 ha _ _
  have hh0 : 0 < h := by dsimp [h]; exact_mod_cast (show 0 < complexity g d.length by omega)
  have hV : 0 ≤ V := Finset.sum_nonneg (fun k hk => mul_nonneg (by positivity) (hE _))
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  change |profile P g d Y - truncationValue (formalProfile P Y d) L (1 / h)| ≤
    D * (V + B ^ L) * Z ^ L / h ^ L * Real.exp ((σ₁ + a) * d.sum)
  have hcoeff (C b : ℝ) (hC : 0 ≤ C) (hCD : C ≤ D) (hb : 0 ≤ b) (hbB : b ≤ B) :
      C * b ^ L ≤ D * (V + B ^ L) := by
    exact (mul_le_mul hCD (pow_le_pow_left₀ hb hbB L) (pow_nonneg hb L) hD).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hV) hD)
  by_cases hsmall : Z / h < δ
  · have hsmall2 : Z / h < 1 / 2 := hsmall.trans_le hδ2
    by_cases hlargeD : h / 4 ≤ d.sum
    · have hb := hdegree M hMdM a ha haA g L d hd hs hh (by omega) Y hY (hsmall.le.trans (min_le_right _ _)) hlargeD
      have hb' : |profile P g d Y - truncationValue (formalProfile P Y d) L (1 / h)| ≤ Cd * Bd ^ L * F := by
        simp only [truncationValue_at_inverse, formalProfile, PowerSeries.coeff_mk]
        convert hb using 1; dsimp [F, Z, h]; ring
      apply hb'.trans
      have ht := mul_le_mul_of_nonneg_right (hcoeff Cd Bd hCd.le (by dsimp [D]; linarith) hBd.le hBdB) hF
      convert ht using 1; dsimp only [F, Z, h, V]; ring
    · have hg := linear_weight_parent_genus_large g d.length L M A a hAM ha haA hh hsmall2
      have hvalid : d.sum ≤ dimension g d.length := by
        have hdim : complexity g d.length ≤ dimension g d.length := by unfold complexity dimension; omega
        have hdimR : h ≤ (dimension g d.length : ℝ) := by dsimp [h]; exact_mod_cast hdim
        have hnot : (d.sum : ℝ) < h / 4 := lt_of_not_ge hlargeD
        have he : (d.sum : ℝ) ≤ dimension g d.length := by linarith
        exact_mod_cast he
      rw [actual_profile_remainder_three_sources P g L d (by omega) (by omega) hd hs hvalid Y (1 / h) hY, abs_neg]
      have hl := hlinear M hMlM a ha haA L hL E hE hprev g d hd hs hh Y hY hsmall2
      have hs' := hsep M hMsM a ha haA L hL E hE hprev g d hd hs hh (hsmall.trans_le (min_le_left _ _)) Y hY
      have hconvL : E (L - 1) + (∑ i ∈ Finset.range (L - 1), Bl ^ i * E (L - 1 - i)) + Bl ^ L ≤ 3 * (V + B ^ L) := by
        have ht := previous_order_linear_convolutions_bound Bl B (by linarith) (by linarith) hBlB L (by omega) E hE
        have hn : 0 ≤ ∑ i ∈ Finset.range (L - 1), Bl ^ i * E (L - 1 - i) := Finset.sum_nonneg (fun i hi => mul_nonneg (by positivity) (hE _))
        have hpow : 0 ≤ B ^ L := by positivity
        dsimp [V] at *
        linarith
      have hconvS : (∑ k ∈ Finset.range L, if 2 ≤ k then Bs ^ k * E (L - k) else 0) + Bs ^ L ≤ V + B ^ L := by
        apply add_le_add _ (pow_le_pow_left₀ (by linarith) hBsB L)
        apply (Finset.sum_le_sum (fun k hk => ?_)).trans (strict_geometric_loss_sum_le_Icc B (by linarith) L E hE)
        by_cases hk2 : 2 ≤ k
        · rw [ite_eq_left hk2, ite_eq_left (by omega : 1 ≤ k)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hBsB k) (hE _)
        · rw [ite_eq_right hk2]
          split_ifs
          · exact mul_nonneg (by positivity) (hE _)
          · exact le_rfl
      have hl' : |mergerCoordinatePathResidual P g d Y L (1 / h) + handleCoordinatePathResidual P g d Y L (1 / h)| ≤ 3 * Dl * F * (V + B ^ L) := by
        apply hl.trans
        convert mul_le_mul_of_nonneg_left hconvL (mul_nonneg hDl.le hF) using 1 <;> dsimp only [F, Z, h, V] <;> ring
      have hs'' : |separatingCoordinatePathResidual P g d Y L (1 / h)| ≤ Ds * F * (V + B ^ L) := by
        apply hs'.trans
        convert mul_le_mul_of_nonneg_left hconvS (mul_nonneg hDs.le hF) using 1; dsimp only [F, Z, h, V]; ring
      have hb := (abs_add_le _ _).trans (add_le_add hl' hs'')
      apply hb.trans
      have ht := mul_le_mul_of_nonneg_right (show 3 * Dl + Ds ≤ D by dsimp [D]; linarith) (mul_nonneg hF (add_nonneg hV (show 0 ≤ B ^ L by positivity)))
      convert ht using 1 <;> dsimp only [F, Z, h, V] <;> ring
  · have hb := (hweight M hMwM a ha haA L (by omega)).1 g d hd hs hh (le_of_not_gt hsmall) Y hY
    apply hb.trans
    have ht := mul_le_mul_of_nonneg_right (hcoeff Cw Bw hCw.le (by dsimp [D]; linarith) hBw.le hBwB) hF
    convert ht using 1 <;> dsimp only [F, Z, h, V] <;> ring

#print axioms global_profile_exponential_stage
end WP.HigherOrder.V5
