import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassChartSmooth

/-! The actual normalized cubic has a unit Jacobian at its original marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Algebra MvPolynomial
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type) [CommRing R] (A B : R)

/-- The affine marked chart uses the derivatives in `Y` and `Z`. -/
abbrev markedChartPresentation := normalizedChartPresentation R A B 1 2 (by decide)

private theorem markedEval_originalPolynomialMap :
    (normalizedMarkedEvaluation R A B).comp (Ideal.Quotient.mk (normalizedChartIdeal R A B 1)) =
      eval₂Hom (RingHom.id R) (![0, 1, 0] : Fin 3 → R) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply, eval₂Hom_C, RingHom.id_apply]
    change normalizedMarkedEvaluation R A B
      (algebraMap R (normalizedChartRing R A B 1) r) = r
    exact normalizedMarkedEvaluation_ground R A B r
  · intro i
    rw [RingHom.comp_apply, eval₂Hom_X']
    exact normalizedMarkedEvaluation_variable R A B i

/-- At the literal marked section, the derivative determinant of the
original normalized cubic is one. -/
theorem normalizedMarkedEvaluation_jacobian :
    normalizedMarkedEvaluation R A B (markedChartPresentation R A B).jacobian = 1 := by
  rw [markedChartPresentation, normalizedChartPresentation_jacobian]
  change ((normalizedMarkedEvaluation R A B).comp
    (Ideal.Quotient.mk (normalizedChartIdeal R A B 1)))
    (pderiv (2 : Fin 3) (equation R A B)) = 1
  rw [markedEval_originalPolynomialMap]
  simp [equation]

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
