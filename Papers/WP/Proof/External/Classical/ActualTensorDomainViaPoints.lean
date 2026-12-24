import Papers.WP.Proof.External.Classical.ActualTensorCoordinateSeparation

/-! Over an algebraically closed field, a finite type domain remains a domain
after tensoring with any domain. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

variable [IsDomain A]

/-- The localization at a nonzero element has a rational closed point. -/
theorem rational_point_nonzero (K : Type) [Field K] [IsAlgClosed K] [Algebra K A]
    [Algebra.FiniteType K A] {a : A} (ha : a ≠ 0) :
    ∃ s : A →ₐ[K] K, s a ≠ 0 := by
  let B := Localization.Away a
  let _ : IsDomain B := Localization.Away.isDomain ha
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let _ : Field (B ⧸ m) := Ideal.Quotient.field m
  let _ : Module.Finite K (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing K _
  let f : B →ₐ[K] K := (IsAlgClosed.lift (R := K)).comp (Ideal.Quotient.mkₐ K m)
  exact ⟨f.comp (IsScalarTower.toAlgHom K A B),
    ((IsLocalization.Away.algebraMap_isUnit (S := B) a).map f).ne_zero⟩

/-- Simultaneous specialization keeps both factors of a prospective zero product
nonzero in the second domain, a contradiction. -/
theorem tensor_domain_via_points (K A B : Type) [Field K] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [IsDomain A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [IsDomain B] : IsDomain (A ⊗[K] B) := by
  suffices NoZeroDivisors (A ⊗[K] B) from NoZeroDivisors.to_isDomain _
  constructor
  intro x y hxy
  by_contra! h
  obtain ⟨l, hl⟩ := exists_contraction_ne_zero h.1
  obtain ⟨m, hm⟩ := exists_contraction_ne_zero h.2
  obtain ⟨s, hs⟩ := rational_point_nonzero K (mul_ne_zero hl hm)
  rw [map_mul, contraction_specialize, contraction_specialize] at hs
  have ht := congrArg (specialize s) hxy
  rw [map_mul, map_zero] at ht
  rcases mul_eq_zero.mp ht with h₁ | h₂
  · simp [h₁] at hs
  · simp [h₂] at hs

end WP.NefFoundations.Hyperplane
