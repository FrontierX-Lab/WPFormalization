import Papers.WP.Proof.External.Classical.ActualLinearFormSpecialization

/-! An independent affine linear equation is prime after extension of
constants. No integrality or nonemptiness of the section is assumed. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

variable {σ E : Type} [Fintype σ] [Field E] [Algebra K E]
  [IsDomain A] [IsAlgClosed K] [Algebra.FiniteType K A] [CharZero K]
  [Algebra K[X] A] [IsScalarTower K K[X] A]

local notation "ι₀" => Option (Option σ)
local notation "R₀" => MvPolynomial ι₀ K
local notation "B₀" => (R₀ ⊗[K] A)
local notation "x₀" => algebraMap K[X] A Polynomial.X

/-- Two independent coordinates of the variety suffice. Every other coordinate
may be redundant. Independence of the coefficients includes the constant term. -/
theorem independent_section_prime (hx : Function.Injective (algebraMap K[X] A))
    {y : A} (hy : Transcendental K[X] y) (v : σ → A)
    {t : Option ι₀ → E} (ht : AlgebraicIndependent K t) :
    (Ideal.span {t none ⊗ₜ[K] (1 : A) -
      specializedValue K (t ∘ some) x₀ y v}).IsPrime := by
  let e := (MvPolynomial.optionEquivLeft K ι₀).symm
  let f : R₀[X] →ₐ[K] E := (MvPolynomial.aeval t).comp e.toAlgHom
  let g : R₀ →ₐ[K] E := f.comp (IsScalarTower.toAlgHom K R₀ (R₀[X]))
  let _ : Algebra (R₀[X]) E := f.toRingHom.toAlgebra
  let _ : Algebra R₀ E := g.toRingHom.toAlgebra
  let _ : IsScalarTower K R₀ E := IsScalarTower.of_algebraMap_eq fun r => (g.commutes r).symm
  let _ : IsScalarTower R₀ (R₀[X]) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hi : Function.Injective (algebraMap (R₀[X]) E) := by
    intro p q hpq
    exact e.injective (ht hpq)
  let _ := incidenceAlgebra K x₀ y v
  let _ : IsScalarTower R₀ (R₀[X]) B₀ :=
    IsScalarTower.of_algebraMap_eq fun r => (aeval_C (genericValue K x₀ y v) r).symm
  let _ : IsDomain (E ⊗[R₀[X]] B₀) := independent_hyperplane_fiber hx hy v E hi
  have hv : algebraMap (R₀[X]) B₀ Polynomial.X = genericValue K x₀ y v :=
    aeval_X (genericValue K x₀ y v)
  have he : algebraMap (R₀[X]) E Polynomial.X = t none := by
    change MvPolynomial.aeval t (e Polynomial.X) = _
    rw [show e Polynomial.X = MvPolynomial.X none from
      MvPolynomial.optionEquivLeft_symm_X K ι₀, MvPolynomial.aeval_X]
  have hs : (fun i => algebraMap R₀ E (MvPolynomial.X i)) = t ∘ some := by
    funext i
    change MvPolynomial.aeval t (e (C (MvPolynomial.X i))) = t (some i)
    rw [show e (C (MvPolynomial.X i)) = MvPolynomial.X (some i) from
      MvPolynomial.optionEquivLeft_symm_C_X K ι₀ i, MvPolynomial.aeval_X]
  have h := specialized_equation_prime (E := E) x₀ y v hv
  rwa [he, hs] at h

end WP.NefFoundations.Hyperplane
