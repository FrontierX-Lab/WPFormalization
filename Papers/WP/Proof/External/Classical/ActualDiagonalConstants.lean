import Papers.WP.Proof.External.Classical.ActualRationalFunctionSquare

/-! A characteristic zero base field contains every algebraic function
on an affine variety whose square is integral. -/

noncomputable section
set_option autoImplicit false

open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]


theorem constant_of_zero_difference [Nontrivial A] {x : A} (hx : difference K x = 0) :
    ∃ r : K, algebraMap K A r = x := by
  obtain ⟨l, hl⟩ := exists_contraction_ne_zero (one_ne_zero (α := A ⊗[K] A))
  have h₁ : l 1 ≠ 0 := by
    intro he
    apply hl
    rw [Algebra.TensorProduct.one_def, contraction_tmul, he, zero_smul]
  have he := congrArg (contraction l) (sub_eq_zero.mp hx)
  rw [contraction_tmul, contraction_tmul] at he
  refine ⟨(l 1)⁻¹ * l x, ?_⟩
  have ht := (inv_smul_eq_iff₀ h₁).mpr he.symm
  rw [← mul_smul, Algebra.smul_def, mul_one] at ht
  exact ht

/-- Over a field of characteristic zero, integrality of the square excludes
new constant functions. -/
theorem constants_of_integral_square (K A : Type) [Field K] [CharZero K]
    [CommRing A] [Nontrivial A] [Algebra K A] [IsDomain (A ⊗[K] A)] :
    IsIntegrallyClosedIn K A := by
  apply isIntegrallyClosedIn_iff.mpr
  refine ⟨(algebraMap K A).injective, ?_⟩
  intro x hx
  apply constant_of_zero_difference
  by_contra h
  exact transcendental_of_difference (algebraMap K A).injective h hx.isAlgebraic

/-- The same descent holds for rational functions. -/
theorem constants_of_function_field (K A F : Type) [Field K] [CharZero K]
    [CommRing A] [IsDomain A] [Algebra K A] [IsDomain (A ⊗[K] A)]
    [Field F] [Algebra A F] [IsFractionRing A F] [Algebra K F] [IsScalarTower K A F] :
    IsIntegrallyClosedIn K F := by
  let _ : IsDomain (F ⊗[K] F) := function_square_domain K A F
  exact constants_of_integral_square K F

end WP.NefFoundations.Hyperplane
