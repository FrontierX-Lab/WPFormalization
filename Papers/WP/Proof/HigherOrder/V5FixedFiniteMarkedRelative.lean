import Papers.WP.Proof.HigherOrder.V5ActualMarkedExtractionInputs
import Papers.WP.Proof.HigherOrder.V5MarkedOptimalModel
import Papers.WP.Proof.Analysis.ParameterInverse

set_option maxHeartbeats 1000000
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

/-- The actual finite factor has a uniform positive lower bound at every fixed order.
The relative error is derived from the already proved complete FE12 theorem. -/
lemma fixed_finite_marked_relative (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) (K : ℕ) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ g : ℕ, H ≤ (complexity g p:ℝ) →
      ∀ Y ∈ Ico (0:ℝ) y₀,
      1/2 ≤ realFiniteMarkedFactor P p (complexity g p) K Y ∧
      |markedF P g p (XR Y)/(markedModel g p Y/Real.pi*
        realFiniteMarkedFactor P p (complexity g p) K Y)-1| ≤
          C/(complexity g p:ℝ)^(K+1) := by
  obtain ⟨Ω,f,C0,B,c,H0,hΩ,hcover,hC0,hB,hc,hH0,hfa,hf0,hfr,hfb,herr⟩ :=
    actual_marked_extraction_inputs P p hp
  let H := max H0 (max ((K:ℝ)/c) (max (2*B*((K:ℝ)+1)) (4*C0*B)))
  have hH : 0 < H := hH0.trans_le (le_max_left _ _)
  refine ⟨2*C0*B^(K+1)*((K+1).factorial:ℝ),H,by positivity,hH,?_⟩
  intro g hg Y hY
  let h : ℝ := complexity g p
  have hh : 0 < h := hH.trans_le hg
  have hH0h : H0 ≤ h := (le_max_left _ _).trans hg
  have hKh : (K:ℝ)/c ≤ h := ((le_max_left _ _).trans (le_max_right _ _)).trans hg
  have h2B : 2*B*((K:ℝ)+1) ≤ h := ((le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))).trans hg
  have h4CB : 4*C0*B ≤ h := ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))).trans hg
  have hK : (K:ℝ) ≤ c*h := by
    have ht := (div_le_iff₀ hc).mp hKh
    nlinarith
  have hwindow : B*((K:ℝ)+1)/h ≤ 1/2 := (div_le_iff₀ hh).mpr (by linarith)
  have hhalf : 2*C0*B/h ≤ 1/2 := (div_le_iff₀ hh).mpr (by linarith)
  have hYc : Y ∈ Icc (0:ℝ) y₀ := ⟨hY.1,hY.2.le⟩
  have hnear := WP.Analysis.V5.gevrey_one_finite_correction_norm (fun j => f j (Y:ℂ)) C0 B h K
    hC0.le hB.le hh (hf0 _) (fun j => hfb j _ (hcover Y hYc)) hwindow
  have htrace : finiteMarkedFactor f h K (Y:ℂ) = (realFiniteMarkedFactor P p h K Y:ℂ) := by
    simp only [finiteMarkedFactor,realFiniteMarkedFactor,Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_pow]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hfr j Y hYc]
  change ‖finiteMarkedFactor f h K (Y:ℂ)-1‖ ≤ _ at hnear
  rw [htrace,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hnear
  have hT : 1/2 ≤ realFiniteMarkedFactor P p h K Y := by
    have ht := (abs_le.mp (hnear.trans hhalf)).1
    linarith
  refine ⟨hT,?_⟩
  let T := realFiniteMarkedFactor P p h K Y
  have hTpos : 0 < T := by dsimp [T];linarith
  have hrem := herr g K hH0h hK Y hY
  change |Real.pi*markedF P g p (XR Y)/markedModel g p Y-T| ≤
    C0*B^(K+1)*((K+1).factorial:ℝ)/h^(K+1) at hrem
  have hidentity : markedF P g p (XR Y)/(markedModel g p Y/Real.pi*T)-1 =
      (Real.pi*markedF P g p (XR Y)/markedModel g p Y-T)/T := by
    have hs : Stable g p := by
      have hhR : (0:ℝ) < complexity g p := hh
      have hhN : 0 < complexity g p := by exact_mod_cast hhR
      unfold Stable complexity at *
      omega
    have hMY : markedModel g p Y ≠ 0 := (markedModel_pos_parameter g p hs Y hY).ne'
    field_simp [hMY,Real.pi_ne_zero,hTpos.ne']
  change |markedF P g p (XR Y)/(markedModel g p Y/Real.pi*T)-1| ≤ _
  rw [hidentity,abs_div,abs_of_pos hTpos]
  apply (div_le_div_of_nonneg_right hrem hTpos.le).trans
  have hnum : 0 ≤ C0*B^(K+1)*((K+1).factorial:ℝ)/h^(K+1) := by positivity
  calc
    _ ≤ (C0*B^(K+1)*((K+1).factorial:ℝ)/h^(K+1))/(1/2) :=
      div_le_div_of_nonneg_left hnum (by norm_num) hT
    _ = _ := by ring

end WP.HigherOrder.V5
