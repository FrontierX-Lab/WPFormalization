import Papers.WP.Proof.External.Classical.ActualGeometricIntegrity

/-! A hyperplane with algebraically independent parameters on an affine
variety having two independent coordinates cuts out an integral scheme. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

theorem domain_at_independent_parameters (P A E : Type) [CommRing P] [IsDomain P]
    [CharZero P] [CommRing A] [Algebra P A] [Field E] [Algebra P E]
    (hi : Function.Injective (algebraMap P E))
    (hg : let L := FractionRing P
          Algebra.FiniteType L (L ⊗[P] A) ∧ IsDomain (L ⊗[P] A) ∧
            IsDomain ((L ⊗[P] A) ⊗[L] (L ⊗[P] A))) :
    IsDomain (E ⊗[P] A) := by
  let L := FractionRing P
  let _ : Algebra L E := (IsFractionRing.lift (K := L) hi).toAlgebra
  let _ : IsScalarTower P L E :=
    IsScalarTower.of_algebraMap_eq fun p => (IsFractionRing.lift_algebraMap (K := L) hi p).symm
  obtain ⟨hft, hd, hs⟩ := hg
  let _ : IsDomain (E ⊗[L] (L ⊗[P] A)) := geometric_domain_of_square L _ E
  let e := Algebra.TensorProduct.cancelBaseChange P L E E A
  exact Function.Injective.isDomain e.symm e.symm.injective

variable {σ : Type} [Fintype σ]
  [IsDomain A] [IsAlgClosed K] [Algebra.FiniteType K A] [CharZero K]
  [Algebra K[X] A] [IsScalarTower K K[X] A]

local notation "R₀" => MvPolynomial (Option (Option σ)) K
local notation "x₀" => algebraMap K[X] A Polynomial.X

/-- Parameters may lie in any field extension, provided that specialization
of the polynomial parameter ring is injective. -/
theorem independent_hyperplane_fiber (hx : Function.Injective (algebraMap K[X] A))
    {y : A} (hy : Transcendental K[X] y) (v : σ → A)
    (E : Type) [Field E] [Algebra (R₀[X]) E]
    (hi : Function.Injective (algebraMap (R₀[X]) E)) :
    letI := incidenceAlgebra K x₀ y v
    IsDomain (E ⊗[R₀[X]] (R₀ ⊗[K] A)) := by
  let _ := incidenceAlgebra K x₀ y v
  exact domain_at_independent_parameters _ _ E hi
    (generic_fiber_square hx hy v (FractionRing (R₀[X])))

end WP.NefFoundations.Hyperplane
