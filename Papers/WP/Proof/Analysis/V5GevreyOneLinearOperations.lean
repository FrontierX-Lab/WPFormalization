import Papers.WP.Proof.Analysis.GevreyOneMatching

noncomputable section
namespace WP.Analysis
open Filter PowerSeries

lemma inversePowerTruncation_add (f g : WP.HigherOrder.Series) (K : ℕ) (h : ℝ) :
    inversePowerTruncation (f+g) K h =
      inversePowerTruncation f K h+inversePowerTruncation g K h := by
  simp only [inversePowerTruncation, map_add, add_div, Finset.sum_add_distrib]

lemma inversePowerTruncation_neg (f : WP.HigherOrder.Series) (K : ℕ) (h : ℝ) :
    inversePowerTruncation (-f) K h = -inversePowerTruncation f K h := by
  simp only [inversePowerTruncation, map_neg, neg_div, Finset.sum_neg_distrib]

lemma GevreyOneAsymptotic.add (F G : ℝ → ℝ) (f g : WP.HigherOrder.Series)
    (hF : GevreyOneAsymptotic F f) (hG : GevreyOneAsymptotic G g) :
    GevreyOneAsymptotic (fun h => F h+G h) (f+g) := by
  obtain ⟨Cf,Bf,cf,Hf,hCf,hBf,hcf,hHf,hf⟩ := hF
  obtain ⟨Cg,Bg,cg,Hg,hCg,hBg,hcg,hHg,hg⟩ := hG
  refine ⟨Cf+Cg,Bf+Bg,min cf cg,max Hf Hg,by positivity,by positivity,
    lt_min hcf hcg,hHf.trans_le (le_max_left _ _),?_⟩
  intro K h hH hK
  have hHf' := (le_max_left _ _).trans hH
  have hHg' := (le_max_right _ _).trans hH
  have hh : 0 < h := hHf.trans_le hHf'
  have hKf : (K:ℝ) ≤ cf*h := hK.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le)
  have hKg : (K:ℝ) ≤ cg*h := hK.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le)
  rw [inversePowerTruncation_add]
  calc
    _ = |(F h-inversePowerTruncation f K h)+(G h-inversePowerTruncation g K h)| := by congr 1; ring
    _ ≤ |F h-inversePowerTruncation f K h|+|G h-inversePowerTruncation g K h| := abs_add_le _ _
    _ ≤ Cf*Bf^(K+1)*((K+1).factorial:ℝ)/h^(K+1)+
        Cg*Bg^(K+1)*((K+1).factorial:ℝ)/h^(K+1) := add_le_add (hf K h hHf' hKf) (hg K h hHg' hKg)
    _ ≤ Cf*(Bf+Bg)^(K+1)*((K+1).factorial:ℝ)/h^(K+1)+
        Cg*(Bf+Bg)^(K+1)*((K+1).factorial:ℝ)/h^(K+1) := by gcongr <;> linarith
    _ = _ := by ring

lemma GevreyOneAsymptotic.neg (F : ℝ → ℝ) (f : WP.HigherOrder.Series)
    (hF : GevreyOneAsymptotic F f) :
    GevreyOneAsymptotic (fun h => -F h) (-f) := by
  obtain ⟨C,B,c,H,hC,hB,hc,hH,herr⟩ := hF
  refine ⟨C,B,c,H,hC,hB,hc,hH,?_⟩
  intro K h hh hK
  rw [inversePowerTruncation_neg, neg_sub_neg, abs_sub_comm]
  exact herr K h hh hK

lemma GevreyOneAsymptotic.congr (F G : ℝ → ℝ) (f : WP.HigherOrder.Series)
    (hF : GevreyOneAsymptotic F f) (he : F =ᶠ[atTop] G) :
    GevreyOneAsymptotic G f := by
  obtain ⟨C,B,c,H,hC,hB,hc,hH,herr⟩ := hF
  obtain ⟨H',hH'⟩ := eventually_atTop.1 he
  refine ⟨C,B,c,max H H',hC,hB,hc,hH.trans_le (le_max_left _ _),?_⟩
  intro K h hh hK
  rw [←hH' h ((le_max_right _ _).trans hh)]
  exact herr K h ((le_max_left _ _).trans hh) hK

lemma inversePowerTruncation_rescale (f : WP.HigherOrder.Series)
    (K : ℕ) (a h : ℝ) (ha : a ≠ 0) :
    inversePowerTruncation (PowerSeries.rescale a⁻¹ f) K h =
      inversePowerTruncation f K (a*h) := by
  unfold inversePowerTruncation
  apply Finset.sum_congr rfl
  intro j _
  rw [PowerSeries.coeff_rescale, mul_pow, inv_pow]
  field_simp

lemma GevreyOneAsymptotic.rescale_argument (F : ℝ → ℝ) (f : WP.HigherOrder.Series)
    (hF : GevreyOneAsymptotic F f) (a : ℝ) (ha : 0 < a) :
    GevreyOneAsymptotic (fun h => F (a*h)) (PowerSeries.rescale a⁻¹ f) := by
  obtain ⟨C,B,c,H,hC,hB,hc,hH,herr⟩ := hF
  refine ⟨C,B/a,c*a,H/a,hC,div_pos hB ha,mul_pos hc ha,div_pos hH ha,?_⟩
  intro K h hh hK
  have hH' : H ≤ a*h := by
    have he := (div_le_iff₀ ha).mp hh
    linarith
  rw [inversePowerTruncation_rescale f K a h ha.ne']
  have he := herr K (a*h) hH' (by simpa only [mul_assoc] using hK)
  convert he using 1
  rw [div_pow, mul_pow]
  field_simp

end WP.Analysis
