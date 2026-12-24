import Papers.WP.Proof.External.Classical.ActualTensorDomainViaPoints

/-! The difference of two generic affine linear forms, evaluated at the two
points of an affine product, has a domain quotient. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

variable [IsAlgClosed K] [IsDomain A] [Algebra.FiniteType K A]
  [Algebra K[X] A] [IsScalarTower K K[X] A]

local notation "x₀" => algebraMap K[X] A Polynomial.X

/-- The first two independent coordinates suffice for primality. Arbitrary other
terms in the remaining parameters may be left unchanged. -/
theorem generic_linear_difference_prime (hx : Function.Injective (algebraMap K[X] A))
    {y : A} (hy : Transcendental K[X] y) {σ : Type} (c : MvPolynomial σ (A ⊗[K] A)) :
    (Ideal.span {C (C (MvPolynomial.C (difference K x₀))) * Polynomial.X +
      C (C (MvPolynomial.C (difference K y)) * Polynomial.X + C c)}).IsPrime := by
  let _ : IsDomain (A ⊗[K] A) := tensor_domain_via_points K A A
  exact prime_plane_with_tail (first_coordinate_difference_ne_zero hx)
    (diagonal_regular_pair hx hy) c

end WP.NefFoundations.Hyperplane
