import Papers.WP.Proof.Analysis.HadamardZeroCounting
import Papers.WP.Proof.Analysis.RootCountingSummability
import Papers.WP.Proof.Analysis.HadamardProduct

/-! The original Hadamard hypotheses already imply an entire canonical product
with exactly the supplied zero set. Identification with f/f(0) is separate. -/
noncomputable section
namespace WP.Analysis

theorem sqrt_growth_roots_reciprocal_summable
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hzero : f 0 ≠ 0)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hgrowth : ∀ z : ℂ, ‖f z‖ ≤ A * Real.exp (B * Real.sqrt ‖z‖))
    (roots : ℕ → ℂ) (hinj : Function.Injective roots)
    (hroots : ∀ n, f (roots n) = 0) (hsimple : ∀ n, deriv f (roots n) ≠ 0) :
    Summable (fun n => ‖roots n‖⁻¹) := by
  obtain ⟨C, hC, hcount⟩ := sqrt_growth_simple_roots_count f hf hzero A B hA hB
    hgrowth roots hinj hroots hsimple
  exact summable_inv_norm_of_sqrt_count roots C hC (fun s R hR hs => hcount R hR s hs)

/-- A direct consequence of the complete original Hadamard hypotheses: the
actual unconditional product exists and has exactly the original zeros.
The final normalized factorization equality is not claimed here. -/
theorem sqrt_growth_canonical_product
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hzero : f 0 ≠ 0)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hgrowth : ∀ z : ℂ, ‖f z‖ ≤ A * Real.exp (B * Real.sqrt ‖z‖))
    (roots : ℕ → ℂ) (hinj : Function.Injective roots)
    (hroots : ∀ z : ℂ, f z = 0 ↔ ∃ n, z = roots n)
    (hsimple : ∀ n, deriv f (roots n) ≠ 0) :
    Summable (fun n => ‖roots n‖⁻¹) ∧
      Differentiable ℂ (genusZeroProduct roots) ∧
      genusZeroProduct roots 0 = 1 ∧
      (∀ z, HasProd (fun n => 1 - z / roots n) (genusZeroProduct roots z)) ∧
      (∀ z, genusZeroProduct roots z = 0 ↔ f z = 0) := by
  have hroot (n : ℕ) : f (roots n) = 0 := (hroots _).mpr ⟨n, rfl⟩
  have hne (n : ℕ) : roots n ≠ 0 := by
    intro h
    exact hzero (h ▸ hroot n)
  have hs := sqrt_growth_roots_reciprocal_summable f hf hzero A B hA hB
    hgrowth roots hinj hroot hsimple
  exact ⟨hs, genusZeroProduct_differentiable roots hs, genusZeroProduct_zero roots,
    genusZeroProduct_hasProd roots hs,
    fun z => (genusZeroProduct_eq_zero_iff roots hne hs z).trans (hroots z).symm⟩

end WP.Analysis
