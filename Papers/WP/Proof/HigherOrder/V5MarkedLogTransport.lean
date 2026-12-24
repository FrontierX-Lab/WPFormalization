import Papers.WP.Proof.HigherOrder.V5ScalarCuspInverse
import Papers.WP.Proof.HigherOrder.AllOrderLogVariation

/-! Genuine transport of the actual marked logarithm from the original C2
scalar remainder. The derivative and finite inverse identities are unchanged;
the quantitative estimate is newly single-factorial on the linear window. -/
noncomputable section
open Set PowerSeries
namespace WP.HigherOrder.V5
lemma actual_log_transport_gevrey_one_of_scalar (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (Cs Bs Ms : ℝ) (hCs : 0 < Cs) (hBs : 0 < Bs) (hMs : 0 ≤ Ms)
    (hscalar : ∀ g : ℕ, Stable g p → 1 ≤ complexity g p → ∀ L : ℕ, 1 ≤ L →
      ∀ Y ∈ Icc (0:ℝ) y₀,
      |cuspCorrection P g p Y-∑ j ∈ Finset.range L, cuspCoefficient P Y p j/(complexity g p:ℝ)^j|+
      |genusCorrection P g p Y-∑ j ∈ Finset.range L, genusCoefficient P Y p j/(complexity g p:ℝ)^j| ≤
        Cs*Bs^L*((p:ℝ)+Ms*L)^L/(complexity g p:ℝ)^L) :
    ∃ C B c H : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ 0 < H ∧
      ∀ g : ℕ, Stable g p → 1 ≤ complexity g p → H ≤ (complexity g p:ℝ) →
      ∀ L : ℕ, ((L+2:ℕ):ℝ) ≤ c*(complexity g p:ℝ) → ∀ Y ∈ Ioo (0:ℝ) y₀,
      |(A Y*r Y)*deriv (prefactorLogError P g p) Y-transportTruncation P p L Y (complexity g p:ℝ)| ≤
        C*B^(L+2)*((L+2).factorial:ℝ)/(complexity g p:ℝ)^(L+1) := by
  obtain ⟨C,B,c,H,hC,hB,hc,hH,hbound⟩ := actual_cusp_inverse_gevrey_one_of_scalar
    P p hp Cs Bs Ms hCs hBs hMs hscalar
  refine ⟨C,B,c,H,hC,hB,hc,hH,?_⟩
  intro g hs hhN hg L horder Y hY
  have hh : 0 < (complexity g p:ℝ) := hH.trans_le hg
  rw [prefactorLogError_transport_defect_identity P g p L hp hs Y hY,abs_mul,abs_of_pos hh]
  have hb := hbound g hs hhN hg (L+2) (by omega) horder Y ⟨hY.1.le,hY.2.le⟩
  have hm := mul_le_mul_of_nonneg_left hb hh.le
  apply hm.trans_eq
  rw [show L+2=(L+1)+1 by omega,pow_succ]
  field_simp [hh.ne']
  simp only [pow_succ]
  ring

lemma allOrderCorrectedPrefactorLog_variation_gevrey_one_of_scalar (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (Cs Bs Ms : ℝ) (hCs : 0 < Cs) (hBs : 0 < Bs) (hMs : 0 ≤ Ms)
    (hscalar : ∀ g : ℕ, Stable g p → 1 ≤ complexity g p → ∀ L : ℕ, 1 ≤ L →
      ∀ Y ∈ Icc (0:ℝ) y₀,
      |cuspCorrection P g p Y-∑ j ∈ Finset.range L, cuspCoefficient P Y p j/(complexity g p:ℝ)^j|+
      |genusCorrection P g p Y-∑ j ∈ Finset.range L, genusCoefficient P Y p j/(complexity g p:ℝ)^j| ≤
        Cs*Bs^L*((p:ℝ)+Ms*L)^L/(complexity g p:ℝ)^L) :
    ∃ C B c H : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ 0 < H ∧
      ∀ g : ℕ, Stable g p → 1 ≤ complexity g p → H ≤ (complexity g p:ℝ) → ∀ L : ℕ,
      ((L+2:ℕ):ℝ) ≤ c*(complexity g p:ℝ) →
      ∀ Y ∈ Ico (0:ℝ) y₀, ∀ V ∈ Ico (0:ℝ) y₀, Y ≤ V →
      |allOrderCorrectedPrefactorLog P g p L Y-allOrderCorrectedPrefactorLog P g p L V| ≤
        (C*B^(L+2)*((L+2).factorial:ℝ)/(complexity g p:ℝ)^(L+1))*(Real.log (Z Y)-Real.log (Z V)) := by
  obtain ⟨C,B,c,H,hC,hB,hc,hH,htr⟩ := actual_log_transport_gevrey_one_of_scalar
    P p hp Cs Bs Ms hCs hBs hMs hscalar
  refine ⟨C,B,c,H,hC,hB,hc,hH,?_⟩
  intro g hs hh hg L horder Y hY V hV hYV
  have hsub : Icc Y V ⊆ Ico (0:ℝ) y₀ := fun x hx => ⟨hY.1.trans hx.1,hx.2.trans_lt hV.2⟩
  have hmem (x : ℝ) (hx : x ∈ Ioo Y V) : x ∈ Ioo (0:ℝ) y₀ := ⟨hY.1.trans_lt hx.1,hx.2.trans hV.2⟩
  have hf : ContinuousOn (allOrderCorrectedPrefactorLog P g p L) (Icc Y V) :=
    ((prefactorLogError_continuousOn_parameter P g p hp hs).sub
      ((logarithmicMarkedTruncation_continuousOn P p L hp _).mono Ico_subset_Icc_self)).mono hsub
  rw [abs_sub_comm]
  apply Analysis.log_scale_variation_bound (allOrderCorrectedPrefactorLog P g p L) (fun x => Real.log (Z x))
    Y V _ hYV hf (Analysis.logZ_continuousOn_parameter.mono hsub)
  · intro x hx
    exact (allOrderCorrectedPrefactorLog_hasDerivAt P g p L hp hs x (hmem x hx)).differentiableAt
  · intro x hx
    exact (Analysis.logZ_hasDerivAt_open_parameter x (hmem x hx)).differentiableAt
  · intro x hx
    have hxo := hmem x hx
    have hAr : 0 < A x*r x := mul_pos (Analysis.marked_A_pos x ⟨hxo.1.le,hxo.2.le⟩) (r_pos x ⟨hxo.1.le,hxo.2⟩)
    rw [(allOrderCorrectedPrefactorLog_hasDerivAt P g p L hp hs x hxo).deriv,
      (Analysis.logZ_hasDerivAt_open_parameter x hxo).deriv,abs_div,abs_of_pos hAr]
    have he := htr g hs hh hg L horder x hxo
    calc _ ≤ (C*B^(L+2)*((L+2).factorial:ℝ)/(complexity g p:ℝ)^(L+1))/(A x*r x) := div_le_div_of_nonneg_right he hAr.le
         _ = _ := by ring

end WP.HigherOrder.V5
