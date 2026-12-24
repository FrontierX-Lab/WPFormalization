import Papers.WP.Proof.HigherOrder.V5ActualMarkedExtractionInputs
import Papers.WP.Proof.HigherOrder.V5CanonicalFromMarkedRemainder

/-! The complete actual all-cusp canonical G1 expansion. The frozen FE12
producer is invoked internally; no marked error, analytic coefficient family
or Gaussian comparison premise is added to the final theorem. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set

def ActualCanonicalGevreyOneExtension (a : ℕ → ℝ → ℝ) (C B : ℝ) : Prop :=
  ∃ (Ω : Set ℂ) (aC : ℕ → ℂ → ℂ), IsOpen Ω ∧
    (∀ Y ∈ Icc (0 : ℝ) y₀, (Y : ℂ) ∈ Ω) ∧
    (∀ j, AnalyticOnNhd ℂ (aC j) Ω) ∧
    (∀ j Y, Y ∈ Icc (0 : ℝ) y₀ → aC j Y = (a j Y : ℂ)) ∧
    (∀ j z, z ∈ Ω → ‖aC j z‖ ≤ C * B^j * (j.factorial : ℝ))

theorem actual_canonical_expansion (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C B c H : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ 0 < H ∧
      ActualCanonicalGevreyOneExtension (extractedCoefficient P p) C B ∧
      (∀ j, extractedCoefficient P p j 0 = markedCoefficient P p j 0) ∧
      (∀ g k K : ℕ, H ≤ (complexity g p : ℝ) →
        (K : ℝ) ≤ c*(complexity g p : ℝ) →
        let Y := densityY (2*(k : ℝ)/(complexity g p : ℝ))
        |realCoeff (iteratedDeriv p (Phi P g)) k/extractionQ g p k -
          ∑ j ∈ Finset.range (K+1), extractedCoefficient P p j Y/(complexity g p : ℝ)^j| ≤
            C*B^(K+1)*((K+1).factorial : ℝ)/(complexity g p : ℝ)^(K+1)) ∧
      (∃ c' a C' : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < a ∧ 0 < C' ∧
        ∀ g k : ℕ, H ≤ (complexity g p : ℝ) →
          let Y := densityY (2*(k : ℝ)/(complexity g p : ℝ))
          |realCoeff (iteratedDeriv p (Phi P g)) k/extractionQ g p k -
            ∑ j ∈ Finset.range (⌊c'*(complexity g p : ℝ)⌋₊+1),
              extractedCoefficient P p j Y/(complexity g p : ℝ)^j| ≤
                C'*Real.exp (-a*(complexity g p : ℝ))) := by
  obtain ⟨Ω, f, C0, B0, c0, H0, hΩ, hcover, hC0, hB0, hc0, hH0,
    hf, hf0, hrest, hbound, hmarked⟩ := actual_marked_extraction_inputs P p hp
  obtain ⟨C, B, c, H, hC, hB, hc, hH, hfamily, _hcont, _hzero, h0, _hcritical, herr,
    κ, a, Hopt, hκ, hκc, ha, hHopt, hopt⟩ :=
    Analysis.V5.canonical_expansion_gevrey_one_of_marked_remainder P p hp
      Ω f C0 B0 c0 H0 hΩ hcover hC0 hB0 hc0 hH0 hf hf0 hrest hbound hmarked
  refine ⟨C, B, c, max H Hopt, hC, hB, hc, hH.trans_le (le_max_left _ _), hfamily, h0,
    ?_, κ, a, C, hκ, hκc, ha, hC, ?_⟩
  · intro g k K hg hK
    exact herr g k K ((le_max_left _ _).trans hg) hK
  · intro g k hg
    exact hopt g k ((le_max_right _ _).trans hg)

end WP.HigherOrder.V5
