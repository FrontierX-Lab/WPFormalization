import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveMonicAbsoluteChart
import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicFractionDerivative
import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicAbsoluteDifferentialResolution

/-! Every genuine nonempty monic projection chart of an original
reduced curve has the actual injective conormal differential. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Polynomial KaehlerDifferential
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.MarkedCurves.ActualProjectiveLineMonicPresentation

variable {K : Type} [Field K] {X : Scheme.{0}} {E : X ⟶ projectiveLine K}
  (C : ActualProjectiveLineMonicPresentation E)

/-- Any genuine nonempty projection chart localizes at a nonzero
element of the actual polynomial line ring. -/
theorem absoluteCoefficient_ne_zero (y : projectiveLine K) (hy : y ∈ C.openSet) :
    C.polynomialCoefficient ≠ 0 := by
  let S := Localization.Away C.polynomialCoefficient
  let : Nontrivial S := C.absoluteCoefficient_nontrivial y hy
  have hh : IsUnit (algebraMap K[X] S C.polynomialCoefficient) :=
    IsLocalization.Away.algebraMap_isUnit _
  intro hz
  have hz' := congrArg (algebraMap K[X] S) hz
  rw [hz', map_zero] at hh
  exact (not_isUnit_zero : ¬ IsUnit (0 : S)) hh

/-- The actual monic source ring is reduced because it is the literal
affine section ring of the original reduced curve. -/
theorem absoluteEquation_isReduced [AlgebraicGeometry.IsReduced X] :
    IsReduced (AdjoinRoot C.absolutePolynomial) := by
  let := C.absoluteAlgebra
  exact isReduced_of_injective C.absoluteComparison.toRingEquiv C.absoluteComparison.injective

variable [CharZero K] [AlgebraicGeometry.IsReduced X]

/-- The genuine nonempty chart of an original reduced characteristic-zero
curve has a regular first coefficient in its actual conormal differential. -/
theorem absoluteEquation_derivative_isRegular (y : projectiveLine K) (hy : y ∈ C.openSet) :
    IsRegular (AdjoinRoot.mk C.absolutePolynomial C.absolutePolynomial.derivative) := by
  let S := Localization.Away C.polynomialCoefficient
  let : IsDomain S := IsLocalization.Away.isDomain _ (C.absoluteCoefficient_ne_zero y hy)
  let : CharZero S := charZero_of_injective_algebraMap (algebraMap K S).injective
  let : IsReduced (AdjoinRoot C.absolutePolynomial) := C.absoluteEquation_isReduced
  exact actualMonogenicDerivative_isRegular_of_reduced C.absolutePolynomial_monic

/-- The two ordered actual monic ambient coordinates give an injective
rank-one relation on the original affine source ring. -/
theorem absoluteDifferentialRelation_injective (y : projectiveLine K) (hy : y ∈ C.openSet) :
    Function.Injective (LinearMap.toSpanSingleton (AdjoinRoot C.absolutePolynomial)
      (Fin 2 → AdjoinRoot C.absolutePolynomial)
      (actualMonogenicAbsoluteDifferentialRelation C.absolutePolynomial)) :=
  actualMonogenicAbsoluteDifferentialRelation_injective _
    (C.absoluteEquation_derivative_isRegular y hy)

end WP.AlgebraicGeometry.MarkedCurves.ActualProjectiveLineMonicPresentation
