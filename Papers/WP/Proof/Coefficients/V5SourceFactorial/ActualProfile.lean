import Papers.WP.Proof.Coefficients.V5SourceFactorial.GammaPolynomial
import Papers.WP.Proof.Coefficients.V5StableParentProfile.ParentRatio

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.SourceFactorial
open Set WP.TightSeparating WP.V5.Stage1.StableGenusGamma WP.V5.Stage1.StableParentProfile
open scoped BigOperators

/-- The paper's actual stable exterior genus sum has the polynomial parent
profile g^(1-D-w), with D=hparent-H signed, and every endpoint factor explicit.
All size hypotheses are finite combinatorial ranges, not target estimates. -/
theorem actual_parent_polynomial_profile (P : PsiTheory) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ (g w N : ℕ) (p : Fin w → ℕ),
      2 ≤ g → (∀ i, 1 ≤ p i) → g ≤ totalComplexity w N p →
      g ≤ totalComplexity w N p-w+1 → totalComplexity w N p-w ≤ 2*g-1 →
      ∀ x ∈ Ico (0 : ℝ) xCritical,
      stableGenusValue P w N p x / markedF P g 1 x ≤
        A * C^w * endpointFactor g w N p x * (Real.sqrt (w : ℝ) * (3 : ℝ)^w) *
          (g : ℝ)^(1-((complexity g 1 : ℤ)-(totalComplexity w N p : ℤ))-(w : ℤ)) := by
  obtain ⟨A,C,hA,hC,hbound⟩ := actual_parent_gamma_profile P
  refine ⟨A*(2*Real.sqrt 2),C,mul_pos hA (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))),hC,?_⟩
  intro g w N p hg hp hH hlo hhi x hx
  have hGamma := actual_gamma_polynomial_bound g w N p hg hH hlo hhi
  have hwH : w ≤ totalComplexity w N p := by omega
  rw [deficit_exponent_identity g (totalComplexity w N p) w (by omega) hwH] at hGamma
  have hpos : 0 ≤ A * C^w * endpointFactor g w N p x :=
    mul_nonneg (mul_pos hA (pow_pos hC _)).le (endpointFactor_pos g w N p x hx).le
  calc
    _ ≤ A * C^w * endpointFactor g w N p x *
        (genusGammaSum w N p / gammaWeight (complexity g 1)) := hbound g w N p (by omega) hp x hx
    _ ≤ A * C^w * endpointFactor g w N p x *
        ((2 * Real.sqrt 2 * (Real.sqrt (w : ℝ) * (3 : ℝ)^w)) *
          (g : ℝ)^(1-((complexity g 1 : ℤ)-(totalComplexity w N p : ℤ))-(w : ℤ))) :=
      mul_le_mul_of_nonneg_left hGamma hpos
    _ = _ := by ring

end WP.V5.Stage1.SourceFactorial
