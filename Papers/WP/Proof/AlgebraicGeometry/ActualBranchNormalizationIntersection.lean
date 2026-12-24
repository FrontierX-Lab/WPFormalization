import Papers.WP.Proof.AlgebraicGeometry.ActualBranchGaloisIntersection

/-! Normalization finiteness for the intersection of a normal chart and a Gauss valuation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable {V A U C F K : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [CommRing A] [Algebra V A] [Module.IsTorsionFree V A] [Algebra.FiniteType V A]
    [IsIntegrallyClosed A] [Algebra ℂ A]
    [CommRing U] [IsDomain U] [IsIntegrallyClosed U] [Algebra A U]
    [CommRing C] [IsDomain C] [ValuationRing C] [Algebra ℂ C] [Algebra A C]
    [Field F] [Algebra A F] [Algebra V F] [IsScalarTower V A F] [IsFractionRing A F]
    [Module.IsTorsionFree V F] [Algebra C F] [IsFractionRing C F]
    [Algebra U F] [IsFractionRing U F]
    [IsScalarTower A U F] [IsScalarTower A C F]
    [Field K] [IsAlgClosed K]

set_option maxHeartbeats 1200000 in
-- The three chart maps to the normal closure have the same fraction field.
theorem normalization_intersection (M : Submonoid A) [IsLocalization M C]
    (hv : ∀ a : V, a ≠ 0 → IsUnit (algebraMap A U (algebraMap V A a)))
    (ι : K →+* F) (hs : ∀ b : F,
      ∃ (c : K) (u : C), IsUnit u ∧ algebraMap C F u * ι c = b)
    (h : ∀ b : F, b ∈ Set.range (algebraMap U F) → b ∈ Set.range (algebraMap C F) →
      b ∈ Set.range (algebraMap A F))
    (L : Type) [Field L] [Algebra A L] [Algebra F L] [IsScalarTower A F L]
    [FiniteDimensional F L] : Module.Finite A (integralClosure A L) := by
  let : CharZero C := charZero_of_injective_algebraMap (algebraMap ℂ C).injective
  let : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective C F)
  let E := IntermediateField.normalClosure F L (AlgebraicClosure L)
  let : IsGalois F E := IsGalois.mk
  let : Algebra A E := ((algebraMap F E).comp (algebraMap A F)).toAlgebra
  let : IsScalarTower A F E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A L E := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [IsScalarTower.algebraMap_apply A F E, IsScalarTower.algebraMap_apply A F L,
      IsScalarTower.algebraMap_apply F L E])
  let : Algebra U E := ((algebraMap F E).comp (algebraMap U F)).toAlgebra
  let : Algebra C E := ((algebraMap F E).comp (algebraMap C F)).toAlgebra
  let : IsScalarTower U F E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower C F E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A U E := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [IsScalarTower.algebraMap_apply A F E, IsScalarTower.algebraMap_apply A U F,
      IsScalarTower.algebraMap_apply U F E])
  let : IsScalarTower A C E := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [IsScalarTower.algebraMap_apply A F E, IsScalarTower.algebraMap_apply A C F,
      IsScalarTower.algebraMap_apply C F E])
  let : FiniteDimensional L E := FiniteDimensional.right F L E
  let : Module.Finite A (integralClosure A E) := galois_intersection M hv ι hs h
  exact trace_descent A L E

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
