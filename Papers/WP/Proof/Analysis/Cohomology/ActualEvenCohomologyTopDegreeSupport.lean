import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.DirectSum.Ring
import Mathlib.Basic.Real.Basic

/-! In the direct sum of even cohomology, degree one corresponds to
cohomological degree two. A top-degree readout vanishes on a monomial whose
total degree differs from the selected summand. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators DirectSum

namespace WP.Geometry.Cohomology

variable {J : Type} (A : ℕ → Type) [∀ k, AddCommMonoid (A k)] [DirectSum.GCommSemiring A]

private theorem power_in_degree (a : A 1) (k : ℕ) :
    ∃ x : A k, (DirectSum.of A 1 a) ^ k = DirectSum.of A k x := by
  induction k with
  | zero => exact ⟨GradedMonoid.GOne.one, pow_zero _⟩
  | succ k ih =>
      obtain ⟨x, hx⟩ := ih
      exact ⟨GradedMonoid.GMul.mul x a, by
        rw [pow_succ, hx, DirectSum.of_mul_of]⟩

private theorem product_in_degree (a : J → A 1) (exponents : J → ℕ) (s : Finset J) :
    ∃ x : A (∑ i ∈ s, exponents i),
      (∏ i ∈ s, (DirectSum.of A 1 (a i)) ^ exponents i) =
        DirectSum.of A (∑ i ∈ s, exponents i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact ⟨GradedMonoid.GOne.one, rfl⟩
  | insert i s hi ih =>
      obtain ⟨x, hx⟩ := power_in_degree A (a i) (exponents i)
      obtain ⟨y, hy⟩ := ih
      rw [Finset.sum_insert hi, Finset.prod_insert hi, hx, hy, DirectSum.of_mul_of]
      exact ⟨GradedMonoid.GMul.mul x y, rfl⟩

variable [∀ k, Module ℝ (A k)]

/-- Integration through the specified summand of the even cohomology ring
vanishes on a product of degree-one classes of a different total degree. -/
theorem evenCohomology_topDegree_support [Fintype J]
    {d k : ℕ} (I : A d →ₗ[ℝ] ℝ) (κ : A 1) (ψ : J → A 1) (exponents : J → ℕ)
    (h : k + ∑ i, exponents i ≠ d) :
    (I.comp (DirectSum.component ℝ ℕ A d))
        ((DirectSum.of A 1 κ) ^ k * ∏ i, (DirectSum.of A 1 (ψ i)) ^ exponents i) = 0 := by
  obtain ⟨x, hx⟩ := power_in_degree A κ k
  obtain ⟨y, hy⟩ := product_in_degree A ψ exponents Finset.univ
  rw [hx, hy, DirectSum.of_mul_of]
  change I (DirectSum.component ℝ ℕ A d
    (DirectSum.lof ℝ ℕ A (k + ∑ i, exponents i) (GradedMonoid.GMul.mul x y))) = 0
  rw [DirectSum.component.of, dite_eq_right h, map_zero]

end WP.Geometry.Cohomology
