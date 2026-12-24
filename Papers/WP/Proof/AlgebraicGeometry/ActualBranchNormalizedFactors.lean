import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTotalLineFractions

/-! Each field factor of the generic algebra has finite Dedekind normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open scoped nonZeroDivisors TensorProduct
open TensorProduct Polynomial

variable {R Q : Type} [CommRing R] [IsDedekindDomain R] [CharZero R]
    [CommRing Q] [Algebra R Q]

theorem normalized_field_factor [Algebra (FractionRing R) Q]
    [IsScalarTower R (FractionRing R) Q] [Module.Finite (FractionRing R) Q]
    (p : MaximalSpectrum Q) :
    let P := integralClosure R (Q ⧸ p.asIdeal)
    Module.Finite R P ∧ IsDedekindDomain P ∧ Function.Injective (algebraMap R P) := by
  let F := FractionRing R
  let L := Q ⧸ p.asIdeal
  let _ : Field L := Ideal.Quotient.field _
  let _ : Module.Finite F L :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ F p.asIdeal).toLinearMap
      (Ideal.Quotient.mkₐ_surjective F p.asIdeal)
  let P := integralClosure R L
  refine ⟨IsIntegralClosure.finite R F L P, IsIntegralClosure.isDedekindDomain R F L P, ?_⟩
  have h : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R F L]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective R F)
  intro x y he
  apply h
  rw [IsScalarTower.algebraMap_apply R P L x, IsScalarTower.algebraMap_apply R P L y]
  exact congrArg (algebraMap P L) he

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
