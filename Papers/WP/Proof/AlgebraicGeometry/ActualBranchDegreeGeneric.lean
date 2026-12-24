import Papers.WP.Proof.AlgebraicGeometry.ActualBranchDegreeBound

/-! Bounds on a model embedded into a localized finite flat algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open Polynomial
open scoped TensorProduct

variable {A T D B : Type} [CommRing A] [CommRing T] [CommRing D] [CommRing B]
    [Algebra A T] [Algebra A D] [Algebra A B] [Algebra T B] [IsScalarTower A T B]

theorem uniform_degree [IsDomain A] [IsIntegrallyClosed A]
    (M : Submonoid A) [IsLocalization M T] (hm : M ≤ nonZeroDivisors A)
    [Module.Finite T B] [Module.Flat T B]
    (i : D →ₐ[A] B) (hi : Function.Injective i) (hint : ∀ z : D, _root_.IsIntegral A z) :
    ∃ d : ℕ, ∀ z : D, ∃ p : A[X], p.Monic ∧ p.natDegree ≤ d ∧ aeval z p = 0 := by
  let F := FractionRing A
  let u : T →+* F := IsLocalization.lift (M := M) (g := algebraMap A F)
    (fun m => IsLocalization.map_units F (⟨m.val, hm m.property⟩ : nonZeroDivisors A))
  let : Algebra T F := u.toAlgebra
  have : IsScalarTower A T F := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.lift_eq (M := M) _ a).symm
  have : IsFractionRing T F := IsFractionRing.isFractionRing_of_isLocalization M T F hm
  let E := F ⊗[T] B
  let v : B →ₐ[T] E := Algebra.TensorProduct.includeRight
  have hv : Function.Injective v :=
    Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective T F)
  let g : D →ₐ[A] E := (v.restrictScalars A).comp i
  exact ⟨Module.finrank F E, fun z => bounded_integral_degree F g (hv.comp hi) z (hint z)⟩


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
