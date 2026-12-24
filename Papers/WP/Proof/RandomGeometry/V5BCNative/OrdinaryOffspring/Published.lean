import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.UnmarkedCutRootNormalization

/-! BC arXiv:2508.18792v1, Definition 13 and Proposition 14 on PDF
pp. 45–46. The literal original black-cut-root weights have total mass
one and a finite exponential moment, with the original K=k+1 shift
and its signed critical half-type power. -/

noncomputable section
open scoped ENNReal
namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- The exact ordinary BC offspring normalization and exponential moment. -/
theorem published_raw_offspring :
    (∑' k : ℕ, rawOffspringWeight k)=1 ∧
      ∃ δ : ℝ, 0<δ ∧ (∑' k : ℕ, ENNReal.ofReal (Real.exp (δ*(k:ℝ))) * rawOffspringWeight k) ≠ ∞ :=
  ⟨original_unmarked_offspring_total_one, original_offspring_exponential_moment⟩

end WP.V5.Brownian.BC.OrdinaryOffspring
