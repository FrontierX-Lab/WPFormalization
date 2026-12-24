import Papers.WP.Proof.HigherOrder.PainleveEndpointGevrey

noncomputable section
namespace WP.HigherOrder.V5
open Set

lemma falling_gamma_endpoint_common_window :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ g K : ℕ, 2 ≤ g →
      (K:ℝ) ≤ (1/16:ℝ)*(g:ℝ) →
      |External.normalizedZeroInstanton g-
        ∑ j ∈ Finset.range (K+1), (jumpCoefficient j:ℝ)*
          Real.Gamma (2*(g:ℝ)-1/2-(j:ℝ))/Real.Gamma (2*(g:ℝ)-1/2)| ≤
        C*B^(K+1)*((K+1).factorial:ℝ)/(g:ℝ)^(K+1) := by
  obtain ⟨G⟩ := External.PainleveAnalytic.exists_gikm_data
  obtain ⟨D⟩ := External.PainleveAnalytic.exists_cch_data
  obtain ⟨C,B,hC,hB,herr⟩ := normalizedZeroInstanton_falling_gevrey_of_jump G
    (normalizedPainleveJump_gevrey G D)
  let C' : ℝ := C+2*|External.normalizedZeroInstanton 2-1|+1
  let B' : ℝ := B+1
  have hC' : 0 < C' := by dsimp [C']; positivity
  have hB' : 0 < B' := by dsimp [B']; positivity
  have hCC' : C ≤ C' := by dsimp [C']; linarith [abs_nonneg (External.normalizedZeroInstanton 2-1)]
  have hBB' : B ≤ B' := by dsimp [B']; linarith
  refine ⟨C',B',hC',hB',?_⟩
  intro g K hg hK
  by_cases hg3 : 3 ≤ g
  · have hgr : (3:ℝ) ≤ g := by exact_mod_cast hg3
    have htwor : (2*(K+1):ℕ) ≤ g := by
      have he : 2*((K:ℝ)+1) ≤ (g:ℝ) := by linarith
      exact_mod_cast he
    have he := herr g hg3 (K+1) (by omega) htwor
    rw [Finset.sum_div] at he
    have he' : |External.normalizedZeroInstanton g-
        ∑ j ∈ Finset.range (K+1), (jumpCoefficient j:ℝ)*
          Real.Gamma (2*(g:ℝ)-1/2-(j:ℝ))/Real.Gamma (2*(g:ℝ)-1/2)| ≤
        C*B^(K+1)*((K+1).factorial:ℝ)/(g:ℝ)^(K+1) := by
      simpa only [div_eq_mul_inv,inv_pow] using he
    apply he'.trans
    gcongr
  · have hg2 : g = 2 := by omega
    subst g
    have hK0 : K = 0 := by
      by_contra hn
      have hkN : 1 ≤ K := by omega
      have hkR : (1:ℝ) ≤ K := by exact_mod_cast hkN
      norm_num at hK
      linarith
    subst K
    have hΓ : Real.Gamma ((7/2:ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    norm_num only [Finset.sum_range_one,jumpCoefficient_zero,Rat.cast_one,one_mul,
      Nat.cast_ofNat,Nat.cast_zero,sub_zero] at *
    rw [div_self hΓ]
    norm_num only [zero_add,pow_one,Nat.factorial_one,Nat.cast_one,mul_one]
    have hB1 : 1 ≤ B' := by dsimp [B']; linarith
    have hCe : 2*|External.normalizedZeroInstanton 2-1| ≤ C' := by dsimp [C']; linarith
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    nlinarith [abs_nonneg (External.normalizedZeroInstanton 2-1)]

end WP.HigherOrder.V5
