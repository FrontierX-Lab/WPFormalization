import Papers.WP.Proof.HigherOrder.V5ActualMarkedExtractionInputs
import Papers.WP.Proof.HigherOrder.V5ActualUnmarkedProfileInput
import Papers.WP.Proof.HigherOrder.V5AbsoluteExpansion

/-! The original actual geometric absolute-volume G1 target. All marked
and profile remainder inputs are produced internally. The normal explicit
WeilPeterssonGeometry realization parameter is retained with its actual
cuspVolume and the original leadingVolume/absoluteCoefficient conventions. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set

theorem actual_absolute_expansion (P : PsiTheory) (G : External.WeilPeterssonGeometry P) :
    ∃ C B c : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ ∃ g₀ : ℕ, 2 ≤ g₀ ∧
      (∀ g K : ℕ, g₀ ≤ g → (K : ℝ) ≤ c*(2*(g : ℝ)-1) → ∀ n : ℕ,
        |External.cuspVolume G g n/leadingVolume g n -
          ∑ j ∈ Finset.range (K+1), absoluteCoefficient P j g n/(2*(g : ℝ)-1)^j| ≤
            C*B^(K+1)*((K+1).factorial : ℝ)/(2*(g : ℝ)-1)^(K+1)) ∧
      (∀ g : ℕ, g₀ ≤ g → ∀ j n : ℕ,
        |absoluteCoefficient P j g n| ≤ C*B^j*(j.factorial : ℝ)) ∧
      (∃ C' : ℝ, 0 < C' ∧ ∀ g : ℕ, g₀ ≤ g → ∀ n : ℕ,
        |External.cuspVolume G g n/leadingVolume g n-1| ≤ C'/(g : ℝ)) ∧
      (∃ c' a C' : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < a ∧ 0 < C' ∧
        ∀ g : ℕ, g₀ ≤ g → ∀ n : ℕ,
          |External.cuspVolume G g n/leadingVolume g n -
            ∑ j ∈ Finset.range (⌊c'*(2*(g : ℝ)-1)⌋₊+1),
              absoluteCoefficient P j g n/(2*(g : ℝ)-1)^j| ≤
                C'*Real.exp (-a*(g : ℝ))) := by
  obtain ⟨σ, Cp, Bp, M, _hσ, hσ2, hCp, hBp, hM, hprofile⟩ :=
    actual_all_profile_remainders_small_weight P
  obtain ⟨Ω, f, C0, B0, c0, H0, hΩ, hcover, hC0, hB0, hc0, hH0,
    hf, hf0, hrest, hbound, hmarked⟩ := actual_marked_extraction_inputs P 1 (by norm_num)
  obtain ⟨C, B, c, hC, hB, hc, N, _hN, herr, hnorm, ⟨D, hD, hfirst⟩,
    ⟨κ, a, E, hκ, hκc, ha, hE, hopt⟩⟩ :=
    intro_absolute_gevrey_one_of_marked_and_profile P σ Cp Bp M hσ2 hCp hBp hM hprofile
      Ω f C0 B0 c0 H0 hΩ hcover hC0 hB0 hc0 hH0 hf hf0 hrest hbound hmarked G
  refine ⟨C, B, c, hC, hB, hc, max N 2, le_max_right _ _, ?_, ?_, ⟨D, hD, ?_⟩,
    ⟨κ, a, E, hκ, hκc, ha, hE, ?_⟩⟩
  · intro g K hg hK n
    exact herr g ((le_max_left _ _).trans hg) K hK n
  · intro g hg j n
    exact hnorm g ((le_max_left _ _).trans hg) j n
  · intro g hg n
    exact hfirst g ((le_max_left _ _).trans hg) n
  · intro g hg n
    have he := hopt g ((le_max_left _ _).trans hg) n
    apply he.trans
    apply mul_le_mul_of_nonneg_left _ hE.le
    apply Real.exp_le_exp.mpr
    have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast ((le_max_right _ _).trans hg : 2 ≤ g)
    simpa only [neg_mul] using
      neg_le_neg (mul_le_mul_of_nonneg_left (show (g : ℝ) ≤ 2*(g : ℝ)-1 by linarith) ha.le)

end WP.HigherOrder.V5
