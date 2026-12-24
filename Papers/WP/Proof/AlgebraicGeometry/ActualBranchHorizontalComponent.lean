import Papers.WP.Proof.AlgebraicGeometry.ActualBranchRelativeComponents

/-! A single horizontal component has finite integral closure over the target chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open scoped nonZeroDivisors

variable {A D E : Type} [CommRing A] [IsDomain A] [CommRing D] [IsDomain D]
    [CommRing E] [IsDomain E] [Algebra A D] [Algebra D E]
    [Algebra A E] [IsScalarTower A D E] [Module.Finite D E]

theorem horizontal_component (h : FiniteNormalization A) (M : Submonoid A)
    (hm : M ≤ A⁰) [IsLocalization M D]
    (hi : Function.Injective (algebraMap D E))
    (L : Type) [Field L] [Algebra A L] [Algebra E L] [IsFractionRing E L]
    [IsScalarTower A E L] : Module.Finite A (integralClosure A L) := by
  let F := FractionRing D
  let : Algebra D L := ((algebraMap E L).comp (algebraMap D E)).toAlgebra
  let : IsScalarTower D E L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A D L := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [IsScalarTower.algebraMap_apply A E L, IsScalarTower.algebraMap_apply A D E,
      IsScalarTower.algebraMap_apply D E L])
  obtain ⟨a, ht, hf⟩ := localization_fraction M hm D (FractionRing A)
  let : IsFractionRing A F := IsFractionRing.of_algHom
    (IsFractionRing.liftAlgHom (K := F) (g := IsScalarTower.toAlgHom A D (FractionRing A))
      (IsFractionRing.injective D _))
  have hin : Function.Injective (algebraMap D L) := (IsFractionRing.injective E L).comp hi
  let : Algebra F L := (IsFractionRing.lift (K := F) hin).toAlgebra
  let : IsScalarTower D F L := IsScalarTower.of_algebraMap_eq
    (fun x => (IsFractionRing.lift_algebraMap hin x).symm)
  let : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq (fun x => by
    rw [IsScalarTower.algebraMap_apply A D F, IsScalarTower.algebraMap_apply A D L,
      IsScalarTower.algebraMap_apply D F L])
  let : FiniteDimensional F L := fraction_finite (B := E) hin
  exact h F L

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
