import Papers.WP.Proof.AlgebraicGeometry.ActualBranchIntegralTraceDescent

/-! Integral closures in arbitrary finite extensions at geometric generic points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable (A F L : Type) [CommRing A] [IsDomain A] [ValuationRing A] [Algebra ℂ A]
    [Field F] [Field L] [Algebra A F] [IsFractionRing A F] [Algebra F L] [Algebra A L]
    [IsScalarTower A F L]

variable {K : Type} [Field K] [IsAlgClosed K]

theorem component_finite [FiniteDimensional F L] (ι : K →+* F) (hs : ∀ b : F,
      ∃ (c : K) (u : A), IsUnit u ∧ algebraMap A F u * ι c = b) :
    Module.Finite A (integralClosure A L) := by
  let : CharZero A := charZero_of_injective_algebraMap (algebraMap ℂ A).injective
  let : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective A F)
  let E := IntermediateField.normalClosure F L (AlgebraicClosure L)
  let : IsGalois F E := IsGalois.mk
  let : Algebra A E := ((algebraMap F E).comp (algebraMap A F)).toAlgebra
  let : IsScalarTower A F E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A L E := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [IsScalarTower.algebraMap_apply A F E, IsScalarTower.algebraMap_apply A F L,
      IsScalarTower.algebraMap_apply F L E])
  let : FiniteDimensional L E := FiniteDimensional.right F L E
  let : Module.Finite A (integralClosure A E) := galois_component A F E ι hs
  exact trace_descent A L E

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
