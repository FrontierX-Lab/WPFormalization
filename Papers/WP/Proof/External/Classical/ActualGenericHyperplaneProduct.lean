import Papers.WP.Proof.External.Classical.ActualLinearFormCoordinates

/-! A generic hyperplane on an affine variety with two independent coordinates
has an integral double incidence scheme. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

variable {σ : Type} [Fintype σ]

private theorem difference_add (R : Type) [CommRing R] [Algebra R A] (x y : A) :
    difference R (x + y) = difference R x + difference R y := by
  rw [difference, TensorProduct.add_tmul, TensorProduct.tmul_add, difference, difference]
  abel

private theorem difference_sum (R : Type) [CommRing R] [Algebra R A] (v : σ → A) :
    difference R (∑ i, v i) = ∑ i, difference R (v i) := by
  simp only [difference, TensorProduct.sum_tmul, TensorProduct.tmul_sum, Finset.sum_sub_distrib]

local notation "ι₀" => Option (Option σ)
local notation "R₀" => MvPolynomial ι₀ K
local notation "B₀" => (R₀ ⊗[K] A)

/-- The value of the general linear form on the point of the affine variety. -/
def genericValue (K : Type) [Field K] [Algebra K A] (x y : A) (v : σ → A) :
    MvPolynomial (Option (Option σ)) K ⊗[K] A :=
  MvPolynomial.X none ⊗ₜ[K] x +
    (MvPolynomial.X (some none) ⊗ₜ[K] y +
      ∑ i, MvPolynomial.X (some (some i)) ⊗ₜ[K] v i)

theorem genericValue_difference (x y : A) (v : σ → A) :
    squareEquiv K A ι₀ (difference R₀ (genericValue K x y v)) =
      linearForm (difference K x) (difference K y) (fun i => difference K (v i)) := by
  simp only [genericValue, difference_add, difference_sum, map_add, map_sum,
    squareEquiv_difference, linearForm]

variable [IsAlgClosed K] [IsDomain A] [Algebra.FiniteType K A]
  [Algebra K[X] A] [IsScalarTower K K[X] A]

local notation "x₀" => algebraMap K[X] A Polynomial.X

theorem genericValue_difference_prime (hx : Function.Injective (algebraMap K[X] A))
    {y : A} (hy : Transcendental K[X] y) (v : σ → A) :
    (Ideal.span {difference R₀ (genericValue K x₀ y v)}).IsPrime := by
  apply span_prime_of_equiv (squareEquiv K A ι₀)
  rw [genericValue_difference]
  apply span_prime_of_equiv (splitPair _ σ)
  rw [splitPair_linearForm]
  exact generic_linear_difference_prime hx hy _

/-- Balancing the two copies over the generic value cuts out a domain. -/
theorem generic_incidence_square [Algebra (R₀[X]) B₀] [IsScalarTower R₀ (R₀[X]) B₀]
    (hx : Function.Injective (algebraMap K[X] A))
    {y : A} (hy : Transcendental K[X] y) (v : σ → A)
    (hv : algebraMap (R₀[X]) B₀ Polynomial.X = genericValue K x₀ y v) :
    IsDomain (B₀ ⊗[R₀[X]] B₀) := by
  apply incidence_square_domain
  rw [hv]
  exact genericValue_difference_prime hx hy v

end WP.NefFoundations.Hyperplane
