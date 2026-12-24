import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Prescribed finite jets at the actual affine rational points persist
after adding arbitrarily high monic powers of an original projection coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Polynomial
open scoped Function

namespace WP.AlgebraicGeometry

variable {K B I : Type} [Field K] [CommRing B] [Algebra K B] [Fintype I]
  (q : I → (B →ₐ[K] K))

private abbrev I₀ (i : I) : Ideal B := RingHom.ker (q i).toRingHom

omit [Fintype I] in
private theorem kernels_maximal (i : I) : (I₀ q i).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (q i).toRingHom
    (fun k => ⟨algebraMap K B k, by simp⟩)

omit [Fintype I] in
private theorem coprime_powers (h : Function.Injective (I₀ q)) (m : I → ℕ) :
    Pairwise (IsCoprime on (fun i => I₀ q i ^ m i)) := by
  intro i j hij
  have h₀ : IsCoprime (I₀ q i) (I₀ q j) := Ideal.isCoprime_iff_sup_eq.mpr
    ((kernels_maximal q i).coprime_of_ne (kernels_maximal q j) (h.ne hij))
  exact h₀.pow

omit [Fintype I] in
/-- The original jet values at distinct actual affine points can be
prescribed simultaneously to any stated finite order. -/
theorem actualAffinePrescribeResidueJets [Finite I] (h : Function.Injective (I₀ q))
    (m : I → ℕ) (b : I → B) :
    ∃ c : B, ∀ i, c - b i ∈ I₀ q i ^ m i :=
  Ideal.exists_forall_sub_mem_ideal (coprime_powers q h m) b

private def jetPolynomial (m : I → ℕ) (z : B) : K[X] :=
  ∏ i, (X - C (q i z)) ^ m i

private theorem jetPolynomial_monic (m : I → ℕ) (z : B) : (jetPolynomial q m z).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ _ => (monic_X_sub_C _).pow _)

private theorem jetPolynomial_mem (m : I → ℕ) (z : B) (i : I) :
    aeval z (jetPolynomial q m z) ∈ I₀ q i ^ m i := by
  classical
  have hi : z - algebraMap K B (q i z) ∈ I₀ q i := by
    change q i (z - algebraMap K B (q i z)) = 0
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have hPow : aeval z ((X - C (q i z)) ^ m i) ∈ I₀ q i ^ m i := by
    rw [map_pow, map_sub, aeval_X, aeval_C]
    exact Ideal.pow_mem_pow hi _
  obtain ⟨p, hp⟩ := Finset.dvd_prod_of_mem (fun i => (X - C (q i z)) ^ m i)
    (Finset.mem_univ i)
  change aeval z (∏ i, (X - C (q i z)) ^ m i) ∈ I₀ q i ^ m i
  rw [hp, map_mul]
  exact Ideal.mul_mem_right _ _ hPow

omit [Fintype I] in
/-- One can simultaneously prescribe original finite jets and add monic
polynomials of arbitrarily high degree in the original affine coordinate,
while preserving every prescribed jet. -/
theorem actualAffinePrescribeResidueJets_addMonicPowers [Finite I]
    (h : Function.Injective (I₀ q)) (m : I → ℕ) (b : I → B) (z : B) :
    ∃ (c : B) (p : K[X]), p.Monic ∧ ∀ d : ℕ, ∀ i,
      c + aeval z (X ^ d * p) - b i ∈ I₀ q i ^ m i := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨c, hc⟩ := actualAffinePrescribeResidueJets q h m b
  refine ⟨c, jetPolynomial q m z, jetPolynomial_monic q m z, fun d i => ?_⟩
  rw [add_sub_right_comm, map_mul]
  exact Ideal.add_mem _ (hc i) (Ideal.mul_mem_left _ _ (jetPolynomial_mem q m z i))

end WP.AlgebraicGeometry
