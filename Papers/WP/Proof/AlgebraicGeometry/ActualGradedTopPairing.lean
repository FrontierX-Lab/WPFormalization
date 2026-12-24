import Mathlib.RingTheory.GradedAlgebra.Basic

/-! Integration of a homogeneous product through the actual top-degree projection. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators DirectSum

namespace WP.Geometry.Cohomology

universe u v

/-- Pairing with the specified top-degree component annihilates a product of
degree-one classes whenever its total degree differs from that component. -/
theorem actualTopDegreePairing_mixed_vanish
    {K : Type u} {A : Type v} [CommRing K] [CommRing A] [Algebra K A]
    (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜] {n top : ℕ}
    (integrate : 𝒜 top →ₗ[K] K) (κ : A) (ψ : Fin n → A)
    (hκ : κ ∈ 𝒜 1) (hψ : ∀ i, ψ i ∈ 𝒜 1)
    (m : ℕ) (d : Fin n → ℕ) (hDegree : m + ∑ i, d i ≠ top) :
    integrate (DirectSum.decompose 𝒜 (κ ^ m * ∏ i, ψ i ^ d i) top) = 0 := by
  have hPower : κ ^ m ∈ 𝒜 m := by
    simpa using SetLike.pow_mem_graded m hκ
  have hProduct : (∏ i, ψ i ^ d i) ∈ 𝒜 (∑ i, d i) := by
    simpa using SetLike.prod_pow_mem_graded 𝒜 (F := Finset.univ)
      (fun _ : Fin n => (1 : ℕ)) ψ d (fun i _ => hψ i)
  have hMixed := SetLike.mul_mem_graded hPower hProduct
  rw [DirectSum.decompose_of_mem 𝒜 hMixed, DirectSum.of_eq_of_ne _ _ _ hDegree.symm, map_zero]

end WP.Geometry.Cohomology
