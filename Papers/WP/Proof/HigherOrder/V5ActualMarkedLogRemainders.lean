import Papers.WP.Proof.HigherOrder.V5ActualMarkedScalarInputs
import Papers.WP.Proof.HigherOrder.V5MarkedLogMatching

/-! Actual finite-genus G1 inverse and logarithmic estimates. The only
parameters are the original PsiTheory and a fixed positive marking number;
the scalar remainder producer is proved internally by the complete C2. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma actual_cusp_inverse_gevrey_one (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C B c H : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ 0 < H ∧
      ∀ g : ℕ, Stable g p → 1 ≤ complexity g p → H ≤ (complexity g p:ℝ) →
      ∀ N : ℕ, 1 ≤ N → (N:ℝ) ≤ c*(complexity g p:ℝ) → ∀ Y ∈ Icc (0:ℝ) y₀,
      |(cuspCorrection P g p Y)⁻¹-
        truncationValue ((formalCusp P Y p)⁻¹) N (1/(complexity g p:ℝ))| ≤
          C*B^N*(N.factorial:ℝ)/(complexity g p:ℝ)^N := by
  obtain ⟨Cs, Bs, Ms, hCs, hBs, hMs, hs⟩ := actual_all_scalar_remainders_single_weight P
  exact actual_cusp_inverse_gevrey_one_of_scalar P p hp Cs Bs Ms hCs hBs hMs
    (fun g hstable _hh L hL Y hY => hs g p hp hstable L hL Y hY)

lemma actual_log_transport_gevrey_one (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C B c H : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ 0 < H ∧
      ∀ g : ℕ, Stable g p → 1 ≤ complexity g p → H ≤ (complexity g p:ℝ) →
      ∀ L : ℕ, ((L+2:ℕ):ℝ) ≤ c*(complexity g p:ℝ) → ∀ Y ∈ Ioo (0:ℝ) y₀,
      |(A Y*r Y)*deriv (prefactorLogError P g p) Y-transportTruncation P p L Y (complexity g p:ℝ)| ≤
        C*B^(L+2)*((L+2).factorial:ℝ)/(complexity g p:ℝ)^(L+1) := by
  obtain ⟨Cs, Bs, Ms, hCs, hBs, hMs, hs⟩ := actual_all_scalar_remainders_single_weight P
  exact actual_log_transport_gevrey_one_of_scalar P p hp Cs Bs Ms hCs hBs hMs
    (fun g hstable _hh L hL Y hY => hs g p hp hstable L hL Y hY)

lemma allOrderCorrectedPrefactorLog_variation_gevrey_one (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C B c H : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ 0 < H ∧
      ∀ g : ℕ, Stable g p → 1 ≤ complexity g p → H ≤ (complexity g p:ℝ) → ∀ L : ℕ,
      ((L+2:ℕ):ℝ) ≤ c*(complexity g p:ℝ) →
      ∀ Y ∈ Ico (0:ℝ) y₀, ∀ V ∈ Ico (0:ℝ) y₀, Y ≤ V →
      |allOrderCorrectedPrefactorLog P g p L Y-allOrderCorrectedPrefactorLog P g p L V| ≤
        (C*B^(L+2)*((L+2).factorial:ℝ)/(complexity g p:ℝ)^(L+1))*(Real.log (Z Y)-Real.log (Z V)) := by
  obtain ⟨Cs, Bs, Ms, hCs, hBs, hMs, hs⟩ := actual_all_scalar_remainders_single_weight P
  exact allOrderCorrectedPrefactorLog_variation_gevrey_one_of_scalar P p hp Cs Bs Ms hCs hBs hMs
    (fun g hstable _hh L hL Y hY => hs g p hp hstable L hL Y hY)

lemma actual_marked_log_matching_gevrey_one (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ (C B c : ℝ) (G : ℕ), 0 < C ∧ 0 < B ∧ 0 < c ∧
      ∀ g ≥ G, ∀ L : ℕ, 1 ≤ L →
      ((L+2:ℕ):ℝ) ≤ c*(complexity g p:ℝ) →
      ∀ Y ∈ Ico (0:ℝ) y₀,
      |prefactorLogError P g p Y-logarithmicMarkedTruncation P p (L-1) (complexity g p:ℝ) Y| ≤
        C*B^L*(L.factorial:ℝ)/(complexity g p:ℝ)^L := by
  obtain ⟨Cs, Bs, Ms, hCs, hBs, hMs, hs⟩ := actual_all_scalar_remainders_single_weight P
  exact actual_marked_log_matching_gevrey_one_of_scalar P p hp Cs Bs Ms hCs hBs hMs
    (fun g hstable _hh L hL Y hY => hs g p hp hstable L hL Y hY)

lemma actual_marked_log_uniform_gevrey_one (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C B c h₀ : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ 0 < h₀ ∧
      ∀ (g K : ℕ), h₀ ≤ (complexity g p:ℝ) →
      (K:ℝ) ≤ c*(complexity g p:ℝ) → ∀ Y ∈ Ico (0:ℝ) y₀,
      |prefactorLogError P g p Y-
        ∑ j ∈ Finset.range (K+1), logarithmicMarkedCoefficient P p j Y/(complexity g p:ℝ)^j| ≤
        C*B^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1) := by
  obtain ⟨Cs, Bs, Ms, hCs, hBs, hMs, hs⟩ := actual_all_scalar_remainders_single_weight P
  exact actual_marked_log_uniform_gevrey_one_of_scalar P p hp Cs Bs Ms hCs hBs hMs
    (fun g hstable _hh L hL Y hY => hs g p hp hstable L hL Y hY)

end WP.HigherOrder.V5
