import Papers.WP.Proof.Coefficients.V5GraphCoefficient.Definitions
import Papers.WP.Proof.RandomGeometry.PrimitiveCoefficientRatio

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.GraphCoefficient
open Set RandomGeometry
open scoped BigOperators

lemma sum_genus_complexity_bound {b : ℕ} (p a : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) :
    2 * (∑ i, a i) ≤ exteriorComplexity p a + b := by
  calc
    _ = ∑ i, 2 * a i := Finset.mul_sum _ _ _
    _ ≤ ∑ i, (complexity (a i) (p i) + 1) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := hp i
      unfold complexity
      omega
    _ = _ := by simp [exteriorComplexity,Finset.sum_add_distrib]

lemma allocation_complexity_large {b : ℕ} (p a : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i)
    (g d : ℕ) (ha : ∑ i, a i = g - d) (hg : 2*d + b + 16 ≤ g) :
    1 ≤ complexity g 1 ∧ 16 ≤ exteriorComplexity p a ∧
      (1/2 : ℝ) * (complexity g 1 : ℝ) ≤ (exteriorComplexity p a : ℝ) := by
  have hsum := sum_genus_complexity_bound p a hp
  rw [ha] at hsum
  have hgb : g ≤ exteriorComplexity p a := by omega
  have hg1 : 1 ≤ g := by omega
  refine ⟨by unfold complexity;omega, by omega, ?_⟩
  have hgbR : (g : ℝ) ≤ exteriorComplexity p a := by exact_mod_cast hgb
  rw [primitive_complexity g hg1]
  linarith

lemma mem_genusAllocations {b g d : ℕ} {a : Fin b → Fin (g + 1)} :
    a ∈ genusAllocations b g d ↔ ∑ i, (a i).val = g - d := by
  simp only [genusAllocations,Finset.mem_filter,Finset.mem_univ,true_and]

end WP.V5.Stage1.GraphCoefficient
