import Papers.WP.Proof.HigherOrder.V5FullCanonicalExpansion
import Papers.WP.Proof.HigherOrder.V5MarkedOptimalModel

/-! Extraction uses the marked theorem at its actual single-factorial strength.
The only paper-specific lower input is the same marked expansion; no canonical
extraction, holomorphic extension or exponential model estimate is assumed. -/
noncomputable section
open Set Filter WP.HigherOrder
open scoped Topology
namespace WP.Analysis.V5
theorem canonical_expansion_gevrey_one_of_marked_remainder
    (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (Ω : Set ℂ) (f : ℕ → ℂ → ℂ) (C B c0 H0 : ℝ)
    (hΩ : IsOpen Ω) (hcover : ∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ω)
    (hC : 0 < C) (hB : 0 < B) (hc0 : 0 < c0) (hH0 : 0 < H0)
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) Ω) (hf0 : ∀ z, f 0 z = 1)
    (hrest : ∀ j Y, Y ∈ Icc (0:ℝ) y₀ → f j (Y:ℂ) = (markedCoefficient P p j Y:ℂ))
    (hbound : ∀ j z, z ∈ Ω → ‖f j z‖ ≤ C*B^j*(j.factorial:ℝ))
    (herr : ∀ g K : ℕ, H0 ≤ (complexity g p:ℝ) → (K:ℝ) ≤ c0*(complexity g p:ℝ) →
      ∀ Y ∈ Ico (0:ℝ) y₀,
      |Real.pi*markedF P g p (XR Y)/markedModel g p Y -
        ∑ j ∈ Finset.range (K+1), markedCoefficient P p j Y/(complexity g p:ℝ)^j| ≤
          C*B^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1)) :
    ∃ C B c H : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ 0 < H ∧
      (∃ (Ωa : Set ℂ) (F : ℕ → ℂ → ℂ),
        IsOpen Ωa ∧ (∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ωa) ∧
        (∀ j, AnalyticOnNhd ℂ (F j) Ωa) ∧
        (∀ j Y, Y ∈ Icc (0:ℝ) y₀ → F j (Y:ℂ) = (extractedCoefficient P p j Y:ℂ)) ∧
        ∀ j z, z ∈ Ωa → ‖F j z‖ ≤ C*B^j*(j.factorial:ℝ)) ∧
      (∀ j, ContinuousOn (extractedCoefficient P p j) (Icc (0:ℝ) y₀)) ∧
      (∀ Y, extractedCoefficient P p 0 Y = 1) ∧
      (∀ j, extractedCoefficient P p j 0 = markedCoefficient P p j 0) ∧
      (∀ j, extractedCoefficient P p j y₀ = criticalExtractedCoefficient P p j) ∧
      (∀ g k K : ℕ, H ≤ (complexity g p:ℝ) → (K:ℝ) ≤ c*(complexity g p:ℝ) →
        let Y := densityY (2*(k:ℝ)/(complexity g p:ℝ))
        |realCoeff (iteratedDeriv p (Phi P g)) k/extractionQ g p k -
          ∑ j ∈ Finset.range (K+1), extractedCoefficient P p j Y/(complexity g p:ℝ)^j| ≤
            C*B^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1)) ∧
      (∃ c' a' H' : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < a' ∧ 0 < H' ∧
        ∀ g k : ℕ, H' ≤ (complexity g p:ℝ) →
        let Y := densityY (2*(k:ℝ)/(complexity g p:ℝ))
        |realCoeff (iteratedDeriv p (Phi P g)) k/extractionQ g p k -
          ∑ j ∈ Finset.range (⌊c'*(complexity g p:ℝ)⌋₊+1),
            extractedCoefficient P p j Y/(complexity g p:ℝ)^j| ≤
              C*Real.exp (-a'*(complexity g p:ℝ))) := by
  obtain ⟨κ,a,H,hκ,ha,hH,hmodels⟩ := marked_optimal_model_gevrey_one_of_family
    P p Ω f C B c0 H0 hC hB hc0 hH0 hcover hf0 hrest hbound herr
  exact canonical_expansion_gevrey_one_of_marked_model P p hp Ω f C B κ a H
    hΩ hcover hC hB hκ ha hH hf hf0 hrest hbound hmodels

end WP.Analysis.V5
