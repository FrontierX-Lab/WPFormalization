import Papers.WP.Proof.Marked.V5Foundations.MacroscopicEntropy.SharpMacroscopicGamma
import Papers.WP.Proof.Marked.MacroscopicSeparating
/-! The complete fixed-marking source entropy estimate. The exact binary
entropy exponent is obtained before the uniform actual W log errors. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsMacroscopicEntropyProof
open WP Set Filter
open scoped Topology

lemma fixed_logarithmic_budget (p:ℕ) (B δ:ℝ) (hδ:0 < δ) :
    ∃ G:ℕ,∀ g ≥ G,(2*(p:ℝ)+2)*Real.log (2*(g:ℝ)+p)+3+B ≤ δ*(g:ℝ) := by
  have hx : Tendsto (fun g:ℕ => 2*(g:ℝ)+p) atTop atTop := by
    apply tendsto_atTop_mono (fun g:ℕ => show (g:ℝ) ≤ 2*(g:ℝ)+p by linarith [show (0:ℝ) ≤ (g:ℝ) from Nat.cast_nonneg g, show (0:ℝ) ≤ (p:ℝ) from Nat.cast_nonneg p])
    exact tendsto_natCast_atTop_atTop
  have ht := (Real.tendsto_pow_log_div_mul_add_atTop (1/2) (-(p:ℝ)/2) 1 (by norm_num)).comp hx
  have hlog : Tendsto (fun g:ℕ => Real.log (2*(g:ℝ)+p)/(g:ℝ)) atTop (𝓝 (0:ℝ)) := by
    apply ht.congr'
    exact Eventually.of_forall (fun g => by simp only [Function.comp_def,pow_one];congr 1;ring)
  have hc := (tendsto_natCast_atTop_atTop : Tendsto (fun g:ℕ => (g:ℝ)) atTop atTop).const_div_atTop (3+B)
  have he := (hlog.const_mul (2*(p:ℝ)+2)).add hc
  simp only [mul_zero,add_zero] at he
  have he' : Tendsto (fun g:ℕ => ((2*(p:ℝ)+2)*Real.log (2*(g:ℝ)+p)+3+B)/(g:ℝ)) atTop (𝓝 (0:ℝ)) := by
    apply he.congr'
    exact Eventually.of_forall (fun g => by ring)
  obtain ⟨G,hG⟩ := eventually_atTop.mp (he'.eventually (gt_mem_nhds hδ))
  refine ⟨max G 1,?_⟩
  intro g hg
  have hgp : (0:ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  exact ((div_lt_iff₀ hgp).mp (hG g (by omega))).le

lemma marked_split_sharp_log_ratio_upper (P:PsiTheory) (g p j s c:ℕ)
    (hg:4 ≤ g) (hp:2 ≤ p) (hj:2 ≤ j) (hjhalf:2*j ≤ g)
    (hs:s < p) (hc:c=1 ∨ c=2) (Y:ℝ) (hY:Y∈Icc 0 y₀)
    (B η:ℝ) (hB:0 ≤ B) (hA:Real.log (A Y) ≤ B)
    (he1:|markedLogError P j (s+c) Y| ≤ η*(j:ℝ))
    (he2:|markedLogError P (g-j) (p-s) Y| ≤ η*(g-j:ℕ))
    (he:|markedLogError P g p Y| ≤ η*(g:ℝ)) :
    Real.log (W P j (s+c) Y*W P (g-j) (p-s) Y/W P g p Y) ≤
      -2*(g:ℝ)*(-((j:ℝ)/(g:ℝ))*Real.log ((j:ℝ)/(g:ℝ))-
        (1-(j:ℝ)/(g:ℝ))*Real.log (1-(j:ℝ)/(g:ℝ)))+
          (2*(p:ℝ)+2)*Real.log (2*(g:ℝ)+p)+3+B+2*η*(g:ℝ) := by
  have hcp : 1 ≤ c := by rcases hc with rfl|rfl <;> omega
  have hW1 := W_pos P j (s+c) (by omega) (by unfold Stable;omega) Y hY
  have hW2 := W_pos P (g-j) (p-s) (by omega) (by unfold Stable;omega) Y hY
  have hW := W_pos P g p (by omega) (by unfold Stable;omega) Y hY
  have hΓ1 : 0 < Real.Gamma (complexity j (s+c):ℝ) := Real.Gamma_pos_of_pos (by
    exact_mod_cast (show 0 < complexity j (s+c) by unfold complexity;omega))
  have hΓ2 : 0 < Real.Gamma (complexity (g-j) (p-s):ℝ) := Real.Gamma_pos_of_pos (by
    exact_mod_cast (show 0 < complexity (g-j) (p-s) by unfold complexity;omega))
  have hΓ : 0 < Real.Gamma (complexity g p:ℝ) := Real.Gamma_pos_of_pos (by
    exact_mod_cast (show 0 < complexity g p by unfold complexity;omega))
  have hGamma := actual_gamma_pair_log_entropy g p j s c hg hp hj hjhalf hs hc
  rw [Real.log_div (mul_ne_zero hΓ1.ne' hΓ2.ne') hΓ.ne',Real.log_mul hΓ1.ne' hΓ2.ne'] at hGamma
  have hcomp : complexity j (s+c)+complexity (g-j) (p-s)+(2-c)=complexity g p := by
    rcases hc with rfl|rfl <;> unfold complexity <;> omega
  have hcompR : (complexity j (s+c):ℝ)+(complexity (g-j) (p-s):ℝ)+(2-c:ℕ)=(complexity g p:ℝ) := by
    exact_mod_cast hcomp
  have hdiff : (complexity g p:ℝ)-(complexity j (s+c):ℝ)-(complexity (g-j) (p-s):ℝ)=(2-c:ℕ) := by linarith
  have hA' : ((complexity g p:ℝ)-(complexity j (s+c):ℝ)-(complexity (g-j) (p-s):ℝ))*Real.log (A Y) ≤ B := by
    rw [hdiff]
    rcases hc with rfl|rfl
    · simpa using hA
    · simpa using hB
  have herr : η*(j:ℝ)+η*((g-j:ℕ):ℝ)+η*(g:ℝ)=2*η*(g:ℝ) := by
    rw [Nat.cast_sub (show j ≤ g by omega)]
    ring
  have he1' := (abs_le.mp he1).2
  have he2' := (abs_le.mp he2).2
  have hep := (abs_le.mp he).1
  unfold markedLogError at he1' he2' hep
  rw [Real.log_div (mul_ne_zero hW1.ne' hW2.ne') hW.ne',Real.log_mul hW1.ne' hW2.ne']
  nlinarith

theorem macroscopic_split_entropy_proved (P:PsiTheory) (p c:ℕ) (hp:2 ≤ p)
    (hc:c=1 ∨ c=2) (ε:ℝ) (hε:0 < ε) (_hε':ε ≤ 1/2) :
    ∀ δ:ℝ,0 < δ → ∃ G:ℕ,2 ≤ G ∧ ∀ g ≥ G,∀ j:ℕ,
      ε*g ≤ j → 2*j ≤ g → ∀ s∈Finset.range (p-c+1),∀ Y∈Icc (0:ℝ) y₀,
        Real.log (W P j (s+c) Y*W P (g-j) (p-s) Y/W P g p Y) ≤
          -2*(g:ℝ)*(-((j:ℝ)/(g:ℝ))*Real.log ((j:ℝ)/(g:ℝ))-
            (1-(j:ℝ)/(g:ℝ))*Real.log (1-(j:ℝ)/(g:ℝ)))+δ*g := by
  intro δ hδ
  obtain ⟨B,hB,hA⟩ := A_log_uniform_upper
  obtain ⟨H,hgrowth⟩ := W_uniform_log_growth_finite P (p+1) (δ/4) (by positivity)
  obtain ⟨N,hBudget⟩ := fixed_logarithmic_budget p B (δ/2) (by positivity)
  let G := max (2*H+4) (max N ⌈((H:ℝ)+2)/ε⌉₊)
  refine ⟨G,by dsimp [G];omega,?_⟩
  intro g hg j hj hjhalf s hs Y hY
  have hgH : 2*H+4 ≤ g := (le_max_left _ _).trans hg
  have hgN : N ≤ g := (le_max_left _ _).trans ((le_max_right _ _).trans hg)
  have hgceil : ⌈((H:ℝ)+2)/ε⌉₊ ≤ g := (le_max_right _ _).trans ((le_max_right _ _).trans hg)
  have hlarge : ((H:ℝ)+2)/ε ≤ (g:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hgceil)
  have hchild : (H:ℝ)+2 ≤ (j:ℝ) := by have hh := (div_le_iff₀ hε).mp hlarge; nlinarith
  have hjH : H+2 ≤ j := by exact_mod_cast hchild
  have hs0 := Finset.mem_range.mp hs
  have hsp : s < p := by rcases hc with rfl|rfl <;> omega
  have hq1 : 1 ≤ s+c := by rcases hc with rfl|rfl <;> omega
  have hqM1 : s+c ≤ p+1 := by rcases hc with rfl|rfl <;> omega
  have hq2 : 1 ≤ p-s := by omega
  have he1 : |markedLogError P j (s+c) Y| ≤ (δ/4)*(j:ℝ) := hgrowth _ hq1 hqM1 _ (by omega) Y hY
  have he2 : |markedLogError P (g-j) (p-s) Y| ≤ (δ/4)*(g-j:ℕ) := hgrowth _ hq2 (by omega) _ (by omega) Y hY
  have he : |markedLogError P g p Y| ≤ (δ/4)*(g:ℝ) := hgrowth _ (by omega) (by omega) _ (by omega) Y hY
  have hl := marked_split_sharp_log_ratio_upper P g p j s c (by omega) hp (by omega)
    hjhalf hsp hc Y hY B (δ/4) hB (hA Y hY) he1 he2 he
  have hsmall := hBudget g hgN
  nlinarith

end WP.V5.FoundationsMacroscopicEntropyProof
