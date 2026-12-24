import Papers.WP.Proof.Coefficients.V5StableGenusGamma.GammaComparison
import Papers.WP.Proof.Coefficients.V5StableEnvelope.PositiveMarking

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.StableGenusGamma
open Set Finset WP.TightSeparating
open scoped BigOperators

/-- Exact common physical factors for the original stable vertex models.
The source genus sum fixes every genus-dependent exponent before summing. -/
lemma component_product_factorization (w N : ℕ) (p : Fin w → ℕ)
    (a : Fin w → Fin (N+1)) (ha : a ∈ stableGenusAllocations w N p)
    (Y : ℝ) (hY : Y ∈ Ico (0 : ℝ) y₀) :
    (∏ i, componentScale (a i) (p i) Y) =
      (4 : ℝ)⁻¹^N * (Z Y)⁻¹^(totalComplexity w N p) *
        Real.rpow (r Y) (((∑ i, p i : ℕ) : ℝ)/2) *
          ∏ i, gammaWeight (complexity (a i) (p i)) := by
  have has := (mem_stableGenusAllocations w N p a).mp ha
  have hp : (∑ i, (p i : ℝ)/2) = ((∑ i, p i : ℕ) : ℝ)/2 := by
    rw [←sum_div,Nat.cast_sum]
  simp only [componentScale,prod_mul_distrib,Real.rpow_eq_pow]
  rw [prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,has.1,allocation_complexity_sum w N p a ha]
  rw [←Real.rpow_sum_of_pos (r_pos Y hY) (fun i : Fin w => (p i : ℝ)/2) univ,hp]

end WP.V5.Stage1.StableGenusGamma
