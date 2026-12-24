import Papers.WP.Proof.Volumes.LeadingNormalization
import Papers.WP.Proof.Volumes.OriginNormalization
import Papers.WP.Proof.Volumes.SharpExtractionProof
import Papers.WP.Proof.Volumes.RatioQCusp
import Papers.WP.Proof.Analysis.VolumeProfileShifts

/-! This independent assembly retains the actual positive-cusp ratio proofs,
with imports separated from the deferred zero-cusp endpoint. -/
noncomputable section
namespace WP
open Set

lemma marked_realCoeff_volume_independent (P : PsiTheory) (g p k : ℕ) :
    realCoeff (iteratedDeriv p (Phi P g)) k =
      volumeModel P g (k+p) / ((2*Real.pi^2)^(dimension g (k+p))*(k.factorial:ℝ)) := by
  rw [realCoeff,coeff,Analysis.iteratedDeriv_iteratedDeriv_eq,
    PositiveConvolution.Phi_iteratedDeriv_zero]
  have he : ((shifted P g (List.replicate (k+p) 0) 0:ℂ)/(k.factorial:ℂ)).re =
      shifted P g (List.replicate (k+p) 0) 0/(k.factorial:ℝ) := by norm_cast
  rw [he]
  simp only [volumeModel,mixedBracket,List.sum_replicate,nsmul_zero,pow_zero,one_mul,
    deficit,List.length_replicate,Nat.sub_zero]
  field_simp [Real.pi_ne_zero]

lemma volume_ratio_error_quotient_independent (a b A B t : ℝ) (ht : 0 < t)
    (ha : |a-1| ≤ A/t) (hb : |b-1| ≤ B/t) (hB : B/t ≤ 1/2) :
    |a/b-1| ≤ 2*(A+B)/t := by
  have hb0 : (1:ℝ)/2 ≤ b := by have := (abs_le.mp hb).1; linarith
  have hbn : b ≠ 0 := by linarith
  have he : a/b-1 = ((a-1)-(b-1))/b := by field_simp; ring
  rw [he,abs_div,abs_of_pos (by linarith : 0 < b)]
  apply (div_le_div_iff₀ (by linarith : 0 < b) ht).mpr
  have hab : |(a-1)-(b-1)| ≤ (A+B)/t :=
    (abs_sub (a-1) (b-1)).trans (by rw [add_div]; exact add_le_add ha hb)
  have hAB : 0 ≤ A+B := by
    have := (abs_nonneg ((a-1)-(b-1))).trans hab
    simpa only [zero_mul] using (le_div_iff₀ ht).mp this
  have hmul := (le_div_iff₀ ht).mp hab
  nlinarith only [hmul, mul_nonneg hAB (show 0 ≤ b-1/2 by linarith)]

lemma volume_ratio_error_product_independent (a b A B t : ℝ) (ht : 1 ≤ t)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : |a-1| ≤ A/t) (hb : |b-1| ≤ B/t) :
    |a*b-1| ≤ (A+B+A*B)/t := by
  have ht0 : 0 < t := by linarith
  have he : a*b-1=(a-1)+(b-1)+(a-1)*(b-1) := by ring
  rw [he]
  have hprod : |a-1| * |b-1| ≤ (A/t)*(B/t) :=
    mul_le_mul ha hb (abs_nonneg _) (by positivity)
  have hsum := abs_add_le ((a-1)+(b-1)) ((a-1)*(b-1))
  have hs := abs_add_le (a-1) (b-1)
  rw [abs_mul] at hsum
  have hAB : (A/t)*(B/t) ≤ (A*B)/t := by
    have hAt : 0 ≤ A/t := by positivity
    have hBt : B/t ≤ B := (div_le_iff₀ ht0).mpr (by nlinarith)
    calc
      _ ≤ (A/t)*B := mul_le_mul_of_nonneg_left hBt hAt
      _ = _ := by ring
  rw [add_div,add_div]
  linarith

lemma fixedCuspLeadingScale_pos_independent (g n : ℕ) (hg : 1 ≤ g) :
    0 < fixedCuspLeadingScale g n := by
  have hgR : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  unfold fixedCuspLeadingScale
  positivity

lemma fixedCuspLeadingScale_succ_ratio_independent (g n : ℕ) (hg : 2 ≤ g) :
    fixedCuspLeadingScale g (n+1)/(2*g*fixedCuspLeadingScale g n) /
      (4*Real.pi^2) = 1+((n:ℝ)-2)/(2*g) := by
  have hgR : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have he : 2*g+(n+1)-3=(2*g+n-3)+1 := by omega
  have hec : ((2*g+n-3+1:ℕ):ℝ) = 2*(g:ℝ)+n-2 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]
    push_cast
    ring
  simp only [fixedCuspLeadingScale,he,Nat.factorial_succ,pow_succ,Nat.cast_mul]
  rw [hec]
  have hfac : ((2*g+n-3).factorial:ℝ) ≠ 0 := by positivity
  have hsqrt : Real.sqrt (Real.pi*g) ≠ 0 := by positivity
  have hpow : (4*Real.pi^2)^(2*g+n-3) ≠ (0:ℝ) := by positivity
  field_simp [hfac,hsqrt,hpow,Real.pi_ne_zero,hgR.ne']
  ring

lemma volume_ratio_change_profile_independent (a P Q g A B : ℝ)
    (hg : 1 ≤ g) (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : P ≠ 0)
    (ha : |a/P-1| ≤ A/g) (hp : |P/Q-1| ≤ B/g) :
    |a/Q-1| ≤ (A+B+A*B)/g := by
  have hmul := volume_ratio_error_product_independent _ _ A B g hg hA hB ha hp
  have he : a/Q=(a/P)*(P/Q) := by field_simp [hP]
  rw [he]
  exact hmul

lemma volume_ratios_cusp_at_extraction_density_of_model_bound_independent (P : PsiTheory)
    (hmodel : ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, ∀ g ≥ G, ∀ k : ℕ,
      |((2*Real.pi^2)*extractionQ g 2 k/(2*g*extractionQ g 1 k))/
        profileC (2*(k:ℝ)/complexity g 1)-1| ≤ C/g) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, ∀ g ≥ G, ∀ n : ℕ, 1 ≤ n →
      |(volumeModel P g (n+1)/(2*g*volumeModel P g n))/
          profileC (2*((n-1:ℕ):ℝ)/complexity g 1)-1| ≤ C/g := by
  obtain ⟨A,hA,G₂,ha⟩ := sharp_extraction_proof P 2 (by norm_num)
  obtain ⟨B,hB,G₁,hb⟩ := sharp_extraction_proof P 1 (by norm_num)
  obtain ⟨D,hD,Gₘ,hm⟩ := hmodel
  obtain ⟨K,hK⟩ := exists_nat_gt (2*(A+B))
  let E : ℝ := 2*(A+B)
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨E+D+E*D,by positivity,max (max (max G₂ G₁) Gₘ) (K+2),?_⟩
  intro g hg n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  change |_ /profileC (2*(k:ℝ)/complexity g 1)-1| ≤ _
  have hg2 : 2 ≤ g := by omega
  have hgR : (2:ℝ) ≤ g := by exact_mod_cast hg2
  have hg0 : (0:ℝ) < g := by linarith
  have hcg : g ≤ complexity g 1 := by unfold complexity; omega
  have hcgR : (g:ℝ) ≤ complexity g 1 := by exact_mod_cast hcg
  have hch : (0:ℝ) < complexity g 1 := lt_of_lt_of_le hg0 hcgR
  have hcg2 : g ≤ complexity g 2 := by unfold complexity; omega
  have hcgR2 : (g:ℝ) ≤ complexity g 2 := by exact_mod_cast hcg2
  have hch2 : (0:ℝ) < complexity g 2 := lt_of_lt_of_le hg0 hcgR2
  have ha' : |realCoeff (iteratedDeriv 2 (Phi P g)) k/extractionQ g 2 k-1| ≤ A/g := by
    exact (ha g (by omega) k).trans ((div_le_div_iff₀ hch2 hg0).mpr (by nlinarith))
  have hb' : |realCoeff (iteratedDeriv 1 (Phi P g)) k/extractionQ g 1 k-1| ≤ B/g := by
    exact (hb g (by omega) k).trans ((div_le_div_iff₀ hch hg0).mpr (by nlinarith))
  have hsum : (A+B)/(g:ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ hg0).mpr
    have hKg : (K:ℝ) ≤ g := by exact_mod_cast (show K ≤ g by omega)
    linarith
  have hsmallA : A/(g:ℝ) ≤ 1/2 := (div_le_div_of_nonneg_right (by linarith) hg0.le).trans hsum
  have hsmallB : B/(g:ℝ) ≤ 1/2 := (div_le_div_of_nonneg_right (by linarith) hg0.le).trans hsum
  have hQ1 : extractionQ g 1 k ≠ 0 := by
    intro he
    rw [he,div_zero,zero_sub,abs_neg,abs_one] at hb'
    linarith
  have hQ2 : extractionQ g 2 k ≠ 0 := by
    intro he
    rw [he,div_zero,zero_sub,abs_neg,abs_one] at ha'
    linarith
  have hV : volumeModel P g (k+1) ≠ 0 := by
    intro he
    rw [marked_realCoeff_volume_independent,he,zero_div,zero_div,zero_sub,abs_neg,abs_one] at hb'
    linarith
  have hratio := volume_ratio_error_quotient_independent _ _ A B g hg0 ha' hb' hsmallB
  change |_ - 1| ≤ E/g at hratio
  have hproduct := volume_ratio_error_product_independent _ _ E D g (by linarith) hE.le hD.le
    hratio (hm g (by omega) k)
  have hd : dimension g (k+2)=dimension g (k+1)+1 := by unfold dimension; omega
  have hfac : (k.factorial:ℝ) ≠ 0 := by positivity
  have hpow : (2*Real.pi^2)^(dimension g (k+1)) ≠ (0:ℝ) := by positivity
  have hC : profileC (2*(k:ℝ)/complexity g 1) ≠ 0 :=
    (Analysis.volume_profile_C_pos _ (by positivity)).ne'
  have heq : (volumeModel P g (k+1+1)/(2*g*volumeModel P g (k+1)))/
          profileC (2*(k:ℝ)/complexity g 1) =
      (realCoeff (iteratedDeriv 2 (Phi P g)) k/extractionQ g 2 k)/
        (realCoeff (iteratedDeriv 1 (Phi P g)) k/extractionQ g 1 k)*
      (((2*Real.pi^2)*extractionQ g 2 k/(2*g*extractionQ g 1 k))/
        profileC (2*(k:ℝ)/complexity g 1)) := by
    rw [marked_realCoeff_volume_independent,marked_realCoeff_volume_independent]
    simp only [show k+1+1=k+2 by omega]
    rw [hd,pow_succ]
    field_simp [hQ1,hQ2,hV,hfac,hpow,hC,Real.pi_ne_zero,hg0.ne']
  rw [heq]
  exact hproduct

lemma volume_ratios_cusp_positive_of_extraction_density_independent (P : PsiTheory)
    (hstar : ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, ∀ g ≥ G, ∀ n : ℕ, 1 ≤ n →
      |(volumeModel P g (n+1)/(2*g*volumeModel P g n))/
          profileC (2*((n-1:ℕ):ℝ)/complexity g 1)-1| ≤ C/g) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, ∀ g ≥ G, ∀ n : ℕ, 1 ≤ n →
      |(volumeModel P g (n+1)/(2*g*volumeModel P g n))/profileC ((n:ℝ)/g)-1| ≤ C/g := by
  obtain ⟨A,hA,G,ha⟩ := hstar
  refine ⟨A+4+A*4,by positivity,max G 8,?_⟩
  intro g hg n hn
  have hg8 : 8 ≤ g := by omega
  have hg1 : (1:ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
  have hc : (complexity g 1:ℝ)=2*(g:ℝ)-1 := by
    unfold complexity
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hncast : ((n-1:ℕ):ℝ)=(n:ℝ)-1 := by rw [Nat.cast_sub hn]; norm_num
  have hC : profileC (2*((n-1:ℕ):ℝ)/complexity g 1) ≠ 0 :=
    (Analysis.volume_profile_C_pos _ (by positivity)).ne'
  have hshift := Analysis.volume_profile_C_shift_rate g n hg8 hn
  rw [←hncast,←hc] at hshift
  exact volume_ratio_change_profile_independent _ _ _ g A 4 hg1 hA.le (by norm_num) hC
    (ha g (by omega) n hn) hshift

theorem volume_ratios_cusp_positive_independent (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, ∀ g ≥ G, ∀ n : ℕ, 1 ≤ n →
      |(volumeModel P g (n + 1) / (2 * g * volumeModel P g n)) /
        profileC ((n : ℝ) / g) - 1| ≤ C / g :=
  volume_ratios_cusp_positive_of_extraction_density_independent P
    (volume_ratios_cusp_at_extraction_density_of_model_bound_independent P
      Analysis.ratioQ_cusp_uniform_rate)

end WP
