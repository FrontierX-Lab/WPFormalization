import Papers.WP.Proof.External.Classical.ActualDifferenceDetectsTranscendence

/-! Dominance of the projection of the hyperplane incidence scheme
onto its parameter space. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

variable {σ : Type} [Fintype σ]

local notation "ι₀" => Option (Option σ)
local notation "R₀" => MvPolynomial ι₀ K
local notation "B₀" => (R₀ ⊗[K] A)

theorem genericValue_difference_ne_zero {x : A} (hx : difference K x ≠ 0)
    (y : A) (v : σ → A) :
    difference R₀ (genericValue K x y v) ≠ 0 := by
  intro h
  have he := congrArg (squareEquiv K A ι₀) h
  rw [genericValue_difference, map_zero] at he
  have ht := congrArg (splitPair (A ⊗[K] A) σ) he
  rw [splitPair_linearForm, map_zero] at ht
  have hc := congrArg (fun p => p.coeff 1) ht
  simp only [coeff_add, coeff_C_mul_X, ite_true, coeff_C_succ, add_zero, coeff_zero] at hc
  exact hx ((map_eq_zero_iff _ (MvPolynomial.C_injective σ _)).mp (C_eq_zero.mp hc))

variable [IsDomain A] [IsAlgClosed K] [Algebra.FiniteType K A] [CharZero K]

theorem genericValue_transcendental {x : A} (hx : difference K x ≠ 0)
    (y : A) (v : σ → A) : Transcendental R₀ (genericValue K x y v) := by
  let _ : IsDomain (A ⊗[K] A) := tensor_domain_via_points K A A
  let e := squareEquiv K A ι₀
  let _ : IsDomain (B₀ ⊗[R₀] B₀) := Function.Injective.isDomain e e.injective
  have hi : Function.Injective (algebraMap R₀ B₀) :=
    Algebra.TensorProduct.includeLeft_injective (A := R₀) (S := K) (algebraMap K A).injective
  exact transcendental_of_difference hi (genericValue_difference_ne_zero hx y v)

variable [Algebra K[X] A] [IsScalarTower K K[X] A]

local notation "x₀" => algebraMap K[X] A Polynomial.X

/-- No nonzero parameter polynomial dies in the incidence algebra. -/
theorem incidence_map_injective [Algebra (R₀[X]) B₀] [IsScalarTower R₀ (R₀[X]) B₀]
    (hx : Function.Injective (algebraMap K[X] A))
    (y : A) (v : σ → A)
    (hv : algebraMap (R₀[X]) B₀ Polynomial.X = genericValue K x₀ y v) :
    Function.Injective (algebraMap (R₀[X]) B₀) := by
  have ht := genericValue_transcendental (first_coordinate_difference_ne_zero hx) y v
  have he : aeval (R := R₀) (genericValue K x₀ y v) =
      IsScalarTower.toAlgHom R₀ (R₀[X]) B₀ := by
    apply Polynomial.algHom_ext
    rw [aeval_X]
    exact hv.symm
  rw [transcendental_iff_injective, he] at ht
  exact ht

end WP.NefFoundations.Hyperplane
