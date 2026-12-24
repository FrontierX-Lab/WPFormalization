import Papers.WP.Proof.Coefficients.V5StableParentProfile.ParentRatio

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.StableParentProfile
open Set WP.TightSeparating WP.V5.Stage1.StableGenusGamma
open scoped BigOperators

/-- The actual source numerator divided by its actual parent, with exact
signed endpoint action factors and the full shifted factorial profile. -/
theorem actual_parent_factorial_profile (P : PsiTheory) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ (g w N : ℕ) (p : Fin w → ℕ),
      1 ≤ g → (∀ i, 1 ≤ p i) → 1 ≤ totalComplexity w N p →
      ∀ x ∈ Ico (0 : ℝ) xCritical,
      stableGenusValue P w N p x / markedF P g 1 x ≤
        (A * C^w * endpointFactor g w N p x) *
          ((Real.sqrt (complexity g 1 : ℝ) / Real.sqrt (totalComplexity w N p : ℝ)) *
            (Real.sqrt (w : ℝ) * (3 : ℝ)^w) *
              ((totalComplexity w N p - w).factorial : ℝ) /
                ((complexity g 1-1).factorial : ℝ)) := by
  obtain ⟨A,C,hA,hC,hbound⟩ := actual_parent_gamma_profile P
  refine ⟨A,C,hA,hC,?_⟩
  intro g w N p hg hp hH x hx
  have hΓ := shifted_gamma_ratio_bound w N p (complexity g 1) (by unfold complexity;omega) hH
  have hpos : 0 ≤ A * C^w * endpointFactor g w N p x :=
    mul_nonneg (mul_pos hA (pow_pos hC _)).le (endpointFactor_pos g w N p x hx).le
  exact (hbound g w N p hg hp x hx).trans (mul_le_mul_of_nonneg_left hΓ hpos)

end WP.V5.Stage1.StableParentProfile
