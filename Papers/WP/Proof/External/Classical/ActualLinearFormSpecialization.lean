import Papers.WP.Proof.External.Classical.ActualValueEquationPrime

/-! Interpreting the independent fiber as the ordinary specialized
linear equation in the affine coordinate ring. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

variable {σ E : Type} [Fintype σ] [Field E] [Algebra K E]

/-- A linear combination defined over the parameter field. -/
def specializedValue (K : Type) [Field K] [Algebra K E] [Algebra K A]
    (t : Option (Option σ) → E) (x y : A) (v : σ → A) : E ⊗[K] A :=
  t none ⊗ₜ[K] x + (t (some none) ⊗ₜ[K] y + ∑ i, t (some (some i)) ⊗ₜ[K] v i)

local notation "R₀" => MvPolynomial (Option (Option σ)) K
local notation "B₀" => (R₀ ⊗[K] A)
local notation "t₀" => fun i => algebraMap R₀ E (MvPolynomial.X i)

variable [Algebra (MvPolynomial (Option (Option σ)) K) E]
  [IsScalarTower K (MvPolynomial (Option (Option σ)) K) E]

theorem cancel_genericValue (x y : A) (v : σ → A) :
    Algebra.TensorProduct.cancelBaseChange K R₀ E E A
      ((1 : E) ⊗ₜ[R₀] genericValue K x y v) = specializedValue K t₀ x y v := by
  simp only [genericValue, TensorProduct.tmul_add, TensorProduct.tmul_sum, map_add, map_sum,
    Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one, specializedValue]

theorem specialized_equation_prime [Algebra (R₀[X]) E] [IsScalarTower R₀ (R₀[X]) E]
    [Algebra (R₀[X]) B₀] [IsScalarTower R₀ (R₀[X]) B₀] [IsDomain (E ⊗[R₀[X]] B₀)]
    (x y : A) (v : σ → A)
    (hv : algebraMap (R₀[X]) B₀ Polynomial.X = genericValue K x y v) :
    (Ideal.span {algebraMap (R₀[X]) E Polynomial.X ⊗ₜ[K] (1 : A) -
      specializedValue K t₀ x y v}).IsPrime := by
  let e := Algebra.TensorProduct.cancelBaseChange K R₀ E E A
  let I := Ideal.span {algebraMap (R₀[X]) E Polynomial.X ⊗ₜ[R₀] (1 : B₀) -
    1 ⊗ₜ[R₀] algebraMap (R₀[X]) B₀ Polynomial.X}
  have hI : I.IsPrime := value_equation_prime
  have he := Ideal.map_isPrime_of_equiv e (I := I)
  unfold I e at he
  rw [Ideal.map_span, Set.image_singleton, map_sub, hv, cancel_genericValue,
    show (1 : B₀) = 1 ⊗ₜ[K] 1 from rfl, Algebra.TensorProduct.cancelBaseChange_tmul,
    one_smul] at he
  exact he

end WP.NefFoundations.Hyperplane
