import Papers.WP.Proof.External.Classical.ActualFractionFieldProduct

/-! The affine hyperplane with independent coefficients has finite type integral
generic fiber with integral square. -/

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

/-- The extra parameter is the prescribed value of the linear form. -/
abbrev incidenceAlgebra (K : Type) [Field K] [Algebra K A] (x y : A) (v : σ → A) :
    Algebra ((MvPolynomial (Option (Option σ)) K)[X])
      (MvPolynomial (Option (Option σ)) K ⊗[K] A) :=
  (aeval (R := MvPolynomial (Option (Option σ)) K) (genericValue K x y v)).toRingHom.toAlgebra

variable [IsDomain A] [IsAlgClosed K] [Algebra.FiniteType K A] [CharZero K]
  [Algebra K[X] A] [IsScalarTower K K[X] A]

local notation "x₀" => algebraMap K[X] A Polynomial.X

/-- The natural incidence algebra needs no assumptions about its parameter
map or the generic fiber. The coordinates may include any number of redundant ones. -/
theorem generic_fiber_square (hx : Function.Injective (algebraMap K[X] A))
    {y : A} (hy : Transcendental K[X] y) (v : σ → A)
    (L : Type) [Field L] [Algebra (R₀[X]) L] [IsFractionRing (R₀[X]) L] :
    letI := incidenceAlgebra K x₀ y v
    Algebra.FiniteType L (L ⊗[R₀[X]] B₀) ∧ IsDomain (L ⊗[R₀[X]] B₀) ∧
      IsDomain ((L ⊗[R₀[X]] B₀) ⊗[L] (L ⊗[R₀[X]] B₀)) := by
  let _ := incidenceAlgebra K x₀ y v
  let _ : IsScalarTower R₀ (R₀[X]) B₀ :=
    IsScalarTower.of_algebraMap_eq fun r => (aeval_C (genericValue K x₀ y v) r).symm
  have hv : algebraMap (R₀[X]) B₀ Polynomial.X = genericValue K x₀ y v :=
    aeval_X (genericValue K x₀ y v)
  have hi := incidence_map_injective hx y v hv
  let _ : Algebra.FiniteType (R₀[X]) B₀ :=
    Algebra.FiniteType.of_restrictScalars_finiteType R₀ _ _
  let _ : IsDomain B₀ := tensor_domain_via_points K R₀ A
  let _ : IsDomain (B₀ ⊗[R₀[X]] B₀) := generic_incidence_square hx hy v hv
  exact ⟨Algebra.FiniteType.baseChange L, generic_fiber_domain L hi, generic_square_domain L hi⟩

end WP.NefFoundations.Hyperplane
