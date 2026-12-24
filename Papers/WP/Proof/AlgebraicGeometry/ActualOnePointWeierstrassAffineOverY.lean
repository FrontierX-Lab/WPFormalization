import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassChartPresentation

/-! The finite affine chart of the actual cubic, viewed over the `Y` coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MvPolynomial
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type*) [CommRing R] (A B : R)

/-- With the original `Y` kept as a coefficient, the finite chart is monic in `X`. -/
def affineOverYPolynomial : Polynomial (Polynomial R) :=
  Polynomial.X ^ 3 + (Polynomial.C (Polynomial.C A) * Polynomial.X +
    Polynomial.C (Polynomial.C B - (Polynomial.X : Polynomial R) ^ 2))

abbrev AffineOverYRing := AdjoinRoot (affineOverYPolynomial R A B)

private abbrev xx := AdjoinRoot.root (affineOverYPolynomial R A B)
private abbrev yy := AdjoinRoot.of (affineOverYPolynomial R A B) (Polynomial.X : Polynomial R)

theorem affineOverYPolynomial_monic : (affineOverYPolynomial R A B).Monic := by
  apply Polynomial.monic_X_pow_add
  have h₁ := Polynomial.degree_C_mul_X_le (Polynomial.C A)
  have h₂ := Polynomial.degree_C_le (a := Polynomial.C B - (Polynomial.X : Polynomial R) ^ 2)
  exact (Polynomial.degree_add_le _ _).trans_lt
    (max_lt (h₁.trans_lt (by norm_num)) (h₂.trans_lt (by norm_num)))

private theorem affineOverYRelation : yy R A B ^ 2 = xx R A B ^ 3 +
    algebraMap R (AffineOverYRing R A B) A * xx R A B + algebraMap R (AffineOverYRing R A B) B := by
  have h : (Polynomial.X ^ 3 + (Polynomial.C (Polynomial.C A) * Polynomial.X +
      Polynomial.C (Polynomial.C B - (Polynomial.X : Polynomial R) ^ 2))).eval₂
        (AdjoinRoot.of (affineOverYPolynomial R A B)) (xx R A B) = 0 :=
    AdjoinRoot.eval₂_root _
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C] at h
  rw [map_sub, map_pow] at h
  change xx R A B ^ 3 + (algebraMap R (AffineOverYRing R A B) A * xx R A B +
    (algebraMap R (AffineOverYRing R A B) B - yy R A B ^ 2)) = 0 at h
  linear_combination -h

private def affineOverYValues : Fin 3 → AffineOverYRing R A B := ![xx R A B, yy R A B, 1]

private theorem affineOverYValues_equation :
    eval₂Hom (algebraMap R (AffineOverYRing R A B)) (affineOverYValues R A B)
      (equation R A B) = 0 := by
  have h := affineOverYRelation R A B
  have hX : affineOverYValues R A B 0 = xx R A B := rfl
  have hY : affineOverYValues R A B 1 = yy R A B := rfl
  have hZ : affineOverYValues R A B 2 = 1 := rfl
  rw [equation]
  simp only [map_sub, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X', hX, hY, hZ, one_pow, mul_one]
  linear_combination h

private def affineOverYToChart : AffineOverYRing R A B →+* chartRing R A B 2 :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom (chartGround R A B 2) (chartCoordinate R A B 2 1))
    (chartCoordinate R A B 2 0) (by
      have h := chartEval_equation R A B 2
      simp only [equation, map_sub, map_mul, map_pow, chartEval_C, chartEval_X,
        chartCoordinate_self, one_pow, mul_one] at h
      simp only [affineOverYPolynomial, Polynomial.eval₂_add, Polynomial.eval₂_mul,
        Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_sub]
      linear_combination -h)

/-- The actual affine chart is this monic cubic algebra over the original `Y` polynomial ring. -/
def affineOverYEquiv : chartRing R A B 2 ≃+* AffineOverYRing R A B :=
  chartPresentation R A B 2 (algebraMap R _) (affineOverYValues R A B) rfl
    (affineOverYValues_equation R A B)
    (affineOverYToChart R A B) (by
      apply RingHom.ext
      intro r
      change affineOverYToChart R A B
        (AdjoinRoot.of (affineOverYPolynomial R A B) (Polynomial.C r)) = chartGround R A B 2 r
      rw [affineOverYToChart, AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C])
    (by
      intro i
      fin_cases i <;>
        simp [affineOverYToChart, affineOverYValues, AdjoinRoot.lift_of, AdjoinRoot.lift_root])
    (polynomialAdjoinRoot_eval_surjective (affineOverYPolynomial R A B)
      (affineOverYValues R A B) 1 0 rfl rfl)

theorem affineOverYEquiv_coordinate (i : Fin 3) :
    affineOverYEquiv R A B (chartCoordinate R A B 2 i) = affineOverYValues R A B i :=
  chartDehomogenize_coordinate R A B 2 _ _ rfl (affineOverYValues_equation R A B) i

theorem affineOverYEquiv_ground (r : R) : affineOverYEquiv R A B (chartGround R A B 2 r) =
    algebraMap R (AffineOverYRing R A B) r :=
  chartDehomogenize_ground R A B 2 _ _ rfl (affineOverYValues_equation R A B) r

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
