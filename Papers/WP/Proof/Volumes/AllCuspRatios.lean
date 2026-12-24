import Papers.WP.Proof.Volumes.FixedCuspBase
import Papers.WP.Proof.Volumes.IndependentCuspRatios

noncomputable section
namespace WP

lemma volume_ratios_zero_cusp_add_independent (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, ∀ g ≥ G,
      |(volumeModel P g 1/(2*g*volumeModel P g 0))/profileC 0-1| ≤ C/g := by
  obtain ⟨A,hA,G,herr⟩ := fixed_cusp_zero_one_error_proved P
  have ha : ∀ g ≥ G, |volumeModel P g 1/fixedCuspLeadingScale g 1-1| ≤ A/g :=
    fun g hg => (herr g hg).2
  have hb : ∀ g ≥ G, |volumeModel P g 0/fixedCuspLeadingScale g 0-1| ≤ A/g :=
    fun g hg => (herr g hg).1
  obtain ⟨K,hK⟩ := exists_nat_gt (2*A)
  let D : ℝ := 2*(A+A)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D+1+D,by positivity,max G (K+2),?_⟩
  intro g hg
  have hg2 : 2 ≤ g := by omega
  have hgR : (2:ℝ) ≤ g := by exact_mod_cast hg2
  have hg0 : (0:ℝ) < g := by linarith
  have ha' : |volumeModel P g 1/fixedCuspLeadingScale g 1-1| ≤ A/g := ha g (by omega)
  have hb' : |volumeModel P g 0/fixedCuspLeadingScale g 0-1| ≤ A/g := hb g (by omega)
  have hsmall : A/(g:ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ hg0).mpr
    have hKg : (K:ℝ) ≤ g := by exact_mod_cast (show K ≤ g by omega)
    linarith
  have hq := volume_ratio_error_quotient_independent _ _ A A g hg0 ha' hb' hsmall
  change |_ - 1| ≤ D/g at hq
  have hden : volumeModel P g 0 ≠ 0 := by
    intro hz
    rw [hz,zero_div,zero_sub,abs_neg,abs_one] at hb'
    linarith
  have hs : |fixedCuspLeadingScale g 1/(2*g*fixedCuspLeadingScale g 0)/
      (4*Real.pi^2)-1| ≤ 1/(g:ℝ) := by
    rw [fixedCuspLeadingScale_succ_ratio_independent g 0 hg2]
    norm_num
    rw [abs_div,abs_mul,abs_of_pos hg0]
    norm_num [div_eq_mul_inv]
    ring_nf
    rfl
  have hprod := volume_ratio_error_product_independent _ _ D 1 g (by linarith) hD.le zero_le_one hq hs
  rw [show profileC 0 = 4*Real.pi^2 by simp [profileC]]
  convert hprod using 1
  · congr 2
    have hs0 := (fixedCuspLeadingScale_pos_independent g 0 (by omega)).ne'
    have hs1 := (fixedCuspLeadingScale_pos_independent g 1 (by omega)).ne'
    field_simp [hs0,hs1,hden,Real.pi_ne_zero,hg0.ne']
  · ring

theorem volume_ratios_cusp_all_independent (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, ∀ g ≥ G, ∀ n : ℕ,
      |(volumeModel P g (n+1)/(2*g*volumeModel P g n))/
        profileC ((n : ℝ)/g)-1| ≤ C/g := by
  obtain ⟨A,hA,G₀,ha⟩ := volume_ratios_zero_cusp_add_independent P
  obtain ⟨B,hB,G₁,hb⟩ := volume_ratios_cusp_positive_independent P
  refine ⟨A+B,by positivity,max G₀ G₁,?_⟩
  intro g hg n
  have hg0 : 0 ≤ (g:ℝ) := by positivity
  by_cases hn : n=0
  · subst n
    simp only [Nat.cast_zero,zero_div,zero_add]
    exact (ha g (by omega)).trans (div_le_div_of_nonneg_right (by linarith) hg0)
  · exact (hb g (by omega) n (by omega)).trans
      (div_le_div_of_nonneg_right (by linarith) hg0)

end WP
