import Papers.WP.Proof.Spectral.Huang.LeadingVolume.UniformScalarFactorScaling
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.ScalarFiniteExpansion

/-! Uniform finite expansions for the actual positive-marked scalar ratios
on a shared translated genus scale. -/

noncomputable section
universe u v
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP WP.External WP.HigherOrder PowerSeries

/-- Coefficients and true truncation errors through a prescribed finite order. -/
def ScalarFiniteExpansionAt (u : ℝ) (F : Series) (h R : ℝ) (J : ℕ) : Prop :=
  (∀ j ≤ J, |PowerSeries.coeff j F| ≤ R^j) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ J →
      |u - truncationValue F k (1/h)| ≤ (R/h)^k)

/-- Both elementary positive-marked scalar factors use one uniform budget.
The translated scale may be selected independently of the marked count. -/
theorem actual_marked_scalar_factors_common_scale {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) :
    ∃ D : ℝ, 4 ≤ D ∧ ∀ s p g : ℕ, 1 ≤ p → p ≤ s → 2 ≤ g →
      ∀ h c : ℝ, |c| ≤ 1 → h-c = (complexity g p : ℝ) / s →
      ∀ J : ℕ, 1 ≤ J → D * ((J : ℝ)+1) ≤ h →
    ScalarFiniteExpansionAt
      (4 * Real.pi^2 * (complexity g p : ℝ) * cuspVolume G g p / cuspVolume G g (p+1))
      (complexityShift c (physicalScalarFactorSeries s (formalCusp P 0 p)))
      h (D*((J : ℝ)+1)) J ∧
    ScalarFiniteExpansionAt (cuspVolume G (g-1) (p+2) / cuspVolume G g p)
      (complexityShift c (physicalScalarFactorSeries s (formalGenus P 0 p)))
      h (D*((J : ℝ)+1)) J := by
  obtain ⟨C, B, hC, hB, hSource⟩ := actual_positive_marked_scaled_scalar_expansions G
  let D := scalarFiniteOrderBudget C B
  have hD : 4 ≤ D := by
    unfold D scalarFiniteOrderBudget
    have h : 0 ≤ 4*(C+1)*B + (5*C+1)*(4*(B+2)*Real.exp 1) + 8*(B+2) := by positivity
    linarith
  refine ⟨D, hD, ?_⟩
  intro s p g hp hps hg h c hc hScale J hJ hWin
  obtain ⟨hCoeff, hRem⟩ := hSource s p hp hps
  have ht : (s : ℝ)/(complexity g p : ℝ) = 1/(h-c) := by
    rw [hScale, one_div_div]
  let F₁ := physicalScalarFactorSeries s (formalCusp P 0 p)
  let F₂ := physicalScalarFactorSeries s (formalGenus P 0 p)
  let u₁ := 4 * Real.pi^2 * (complexity g p : ℝ) * cuspVolume G g p / cuspVolume G g (p+1)
  let u₂ := cuspVolume G (g-1) (p+2) / cuspVolume G g p
  have hGen (u : ℝ) (F : Series) (hF0 : PowerSeries.constantCoeff F = 1)
      (hCof : ∀ j, |PowerSeries.coeff j F| ≤ C*B^j*(j.factorial:ℝ))
      (hErr : ∀ k : ℕ, 1 ≤ k → k ≤ J →
        |u - truncationValue F k ((s : ℝ)/(complexity g p : ℝ))| ≤
          C*B^k*(k.factorial:ℝ)*((s : ℝ)/(complexity g p : ℝ))^k) :
      ScalarFiniteExpansionAt u (complexityShift c F) h (D*((J : ℝ)+1)) J := by
    have hF := (scalar_factor_finite_expansion u F C B hC.le hB hF0 hCof).2 h c hc J hJ hWin
    refine ⟨hF.1, hF.2 ?_⟩
    intro k hk hkJ
    simpa only [ht, div_pow, one_pow, mul_one_div] using hErr k hk hkJ
  constructor
  · apply hGen u₁ F₁ (by
      unfold F₁ physicalScalarFactorSeries
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale,
        pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff, formalCusp_constant])
    · intro j
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hCoeff j)
    · intro k hk _
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hRem g k hg hk)
  · apply hGen u₂ F₂ (by
      unfold F₂ physicalScalarFactorSeries
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale,
        pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff, formalGenus_constant])
    · intro j
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hCoeff j)
    · intro k hk _
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hRem g k hg hk)

end WP.V5.Spectral.LeadingPantsVolumeProof
