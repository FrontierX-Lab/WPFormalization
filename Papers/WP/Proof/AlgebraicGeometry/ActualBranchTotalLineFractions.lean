import Papers.WP.Proof.AlgebraicGeometry.ActualBranchSpecialFibrePairs

/-! The total quotient of a finite flat algebra over the line is its generic fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open scoped nonZeroDivisors TensorProduct
open TensorProduct Polynomial

variable {R B Q : Type} [CommRing R] [IsDomain R] [CommRing B] [CommRing Q]
    [Algebra R B] [Algebra B Q] [IsFractionRing B Q] [Module.Finite R B]

theorem line_fractions (R B Q : Type) [CommRing R] [IsDomain R] [CommRing B] [CommRing Q]
    [Algebra R B] [Algebra B Q] [IsFractionRing B Q] [Module.Finite R B] [Module.Flat R B] :
    IsLocalization (Algebra.algebraMapSubmonoid B R⁰) Q := by
  let F := FractionRing R
  let _ : IsFractionRing B (B ⊗[R] F) := actualFlatQuasiFinite_totalQuotient_isFractionRing R B F
  let _ : IsLocalization (Algebra.algebraMapSubmonoid B R⁰) (B ⊗[R] F) :=
    IsLocalization.tensor F R⁰
  exact IsLocalization.isLocalization_of_algEquiv _ (IsLocalization.algEquiv B⁰ (B ⊗[R] F) Q)

variable [Algebra R Q] [IsScalarTower R B Q] [Module.Flat R B]

include B in
theorem finite_fraction_action :
    ∃ _ : Algebra (FractionRing R) Q, IsScalarTower R (FractionRing R) Q ∧
      Module.Finite (FractionRing R) Q := by
  let F := FractionRing R
  let S := Algebra.algebraMapSubmonoid B R⁰
  have hloc : IsLocalization S Q := line_fractions R B Q
  have h (x : R⁰) : IsUnit (algebraMap R Q x) := by
    rw [IsScalarTower.algebraMap_apply R B Q]
    exact IsLocalization.map_units Q (⟨algebraMap R B x, x, x.property, rfl⟩ : S)
  let f : F →+* Q := IsLocalization.lift h
  let _ := f.toAlgebra
  have ht : IsScalarTower R F Q :=
    IsScalarTower.of_algebraMap_eq (fun a => (IsLocalization.lift_eq h a).symm)
  exact ⟨inferInstance, ht, Module.Finite.of_isLocalization R B R⁰⟩

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
