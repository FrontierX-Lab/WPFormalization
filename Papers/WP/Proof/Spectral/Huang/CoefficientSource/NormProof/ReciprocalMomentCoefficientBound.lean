import Papers.WP.Proof.Spectral.Huang.CoefficientSource.NormProof.EndpointPolynomialGridBounds
import Papers.WP.Proof.Spectral.Huang.CoefficientSource.NormProof.EndpointCoefficientExtraction

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.CoefficientComposite
open Polynomial Finset

/-- The finite genuine coefficient series, evaluated at the reciprocal genus. -/
def reciprocalMomentPolynomial (coefficient : ℕ → ℝ) (d : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Icc 1 d, monomial j (coefficient j)

lemma reciprocalMomentPolynomial_eval (coefficient : ℕ → ℝ) (d : ℕ) (g : ℝ) :
    (reciprocalMomentPolynomial coefficient d).eval g⁻¹ =
      ∑ j ∈ Icc 1 d, coefficient j / g ^ j := by
  simp only [reciprocalMomentPolynomial, eval_finsetSum, eval_monomial, inv_pow, div_eq_mul_inv]

lemma reciprocalMomentPolynomial_eval_zero (coefficient : ℕ → ℝ) (d : ℕ) :
    (reciprocalMomentPolynomial coefficient d).eval 0 = 0 := by
  unfold reciprocalMomentPolynomial
  rw [eval_finsetSum]
  apply sum_eq_zero
  intro j hj
  rw [eval_monomial, zero_pow (by have h := (mem_Icc.mp hj).1; omega), mul_zero]

lemma reciprocalMomentPolynomial_natDegree_le (coefficient : ℕ → ℝ) (d : ℕ) :
    (reciprocalMomentPolynomial coefficient d).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le (coefficient j)).trans (mem_Icc.mp hj).2

lemma reciprocalMomentPolynomial_coeff (coefficient : ℕ → ℝ) (d i : ℕ) (h₁ : 1 ≤ i) (hd : i ≤ d) :
    (reciprocalMomentPolynomial coefficient d).coeff i = coefficient i := by
  simp only [reciprocalMomentPolynomial, finsetSum_coeff, coeff_monomial]
  exact sum_eq_single_of_mem i (mem_Icc.mpr ⟨h₁, hd⟩) (fun j _ hj => by simp [hj]) |>.trans
    (ite_eq_left rfl)

/-- Bounded observations and controlled finite expansion residuals at the
actual reciprocal-genus nodes give the coefficient bound for the identical
finite series. The statement imposes no relation between the target index
and the degree of the orbital test. -/
theorem individual_moment_from_integer_genus_samples (coefficient observation : ℕ → ℝ)
    (d i G : ℕ) (h₁ : 1 ≤ i) (hd : i ≤ d) (hG : 0 < G) (hMesh : 8 * d ^ 2 ≤ G)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hsample : ∀ g : ℕ, G ≤ g → |observation g| ≤ M * N)
    (hresidual : ∀ g : ℕ, G ≤ g →
      |observation g - ∑ j ∈ Icc 1 d, coefficient j / (g : ℝ) ^ j| ≤ N) :
    |coefficient i| ≤ (2 * (G : ℝ) * (d : ℝ) ^ 2) ^ i * (2 * ((M + 1) * N)) := by
  let p := reciprocalMomentPolynomial coefficient d
  let B := (M + 1) * N
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hGrid (g : ℕ) (hg : G ≤ g) : |p.eval (g : ℝ)⁻¹| ≤ B := by
    change |(reciprocalMomentPolynomial coefficient d).eval (g : ℝ)⁻¹| ≤ B
    rw [reciprocalMomentPolynomial_eval]
    calc
      _ ≤ |observation g| + |observation g - ∑ j ∈ Icc 1 d, coefficient j / (g : ℝ) ^ j| := by
        simpa only [sub_sub_cancel] using
          abs_sub (observation g) (observation g - ∑ j ∈ Icc 1 d, coefficient j / (g : ℝ) ^ j)
      _ ≤ M * N + N := add_le_add (hsample g hg) (hresidual g hg)
      _ = B := by dsimp [B]; ring
  have hZero : |p.eval 0| ≤ B := by simpa only [p, reciprocalMomentPolynomial_eval_zero, abs_zero] using hB
  have hp := reciprocalMomentPolynomial_natDegree_le coefficient d
  have hInterval := reciprocalGenusGrid_polynomial_bound p d G hp hG hMesh B hZero hGrid
  have hg : 0 < (G : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hG)
  have hNorm := polynomial_coefficient_interval_endpoint_le p d i hp (G : ℝ)⁻¹ hg (2 * B)
    (by positivity) hInterval
  simpa only [p, reciprocalMomentPolynomial_coeff coefficient d i h₁ hd, div_inv_eq_mul, B] using hNorm

end WP.V5.Spectral.CoefficientComposite
