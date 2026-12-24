import Papers.WP.Proof.AlgebraicGeometry.ActualAffineDivisorTangentRestriction

/-! Tests for the logarithmic tangent functional on a spanning set.
The functional and its compatibility with restriction share one definition. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [IsReduced B] [Algebra.FiniteType K B]

/-- To kill a divisor-preserving derivation it suffices to test the logarithmic
tangent functional on generators of the logarithmic differentials. -/
theorem actualAffineDivisorDerivation_eq_zero_of_spanning_tests
    (π : A →ₐ[K] B) (d : Derivation K A A)
    (hd : ∀ (p : B →ₐ[K] K) (a : A), p (π (d a)) = 0)
    (c : A ≃ₗ[A] RingHom.ker π.toRingHom)
    (s : Set ((RingHom.ker π.toRingHom) →ₗ[A] Ω[A⁄K]))
    (hs : Submodule.span A s = ⊤)
    (ht : ∀ t ∈ s, actualAffineDivisorTangentFunctional π d hd c t = 0) :
    d = 0 := by
  apply (actualAffineDivisorTangentFunctional_eq_zero_iff π d hd c).mp
  have hker : Submodule.span A s ≤ LinearMap.ker
      (actualAffineDivisorTangentFunctional π d hd c) :=
    Submodule.span_le.mpr fun t h => LinearMap.mem_ker.mpr (ht t h)
  rw [hs] at hker
  exact LinearMap.ext fun t => LinearMap.mem_ker.mp (hker (by trivial : t ∈ ⊤))

end WP.AlgebraicGeometry.MarkedCurves
