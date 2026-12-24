import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassChartAlgebras
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassChartGenerators

/-! The actual projective charts are the two dehomogenized algebras. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MvPolynomial
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

theorem polynomialAdjoinRoot_eval_surjective {R : Type*} [CommRing R]
    (p : Polynomial (Polynomial R)) (v : Fin 3 → AdjoinRoot p) (i k : Fin 3)
    (hi : v i = AdjoinRoot.of p Polynomial.X) (hk : v k = AdjoinRoot.root p) :
    Function.Surjective (eval₂Hom (algebraMap R (AdjoinRoot p)) v) := by
  let F := eval₂Hom (algebraMap R (AdjoinRoot p)) v
  let S := F.range
  have hCoeffs (r : R) : AdjoinRoot.of p (Polynomial.C r) ∈ S := ⟨C r, eval₂Hom_C _ _ _⟩
  have hVar : AdjoinRoot.of p Polynomial.X ∈ S := ⟨X i, (eval₂Hom_X' _ _ i).trans hi⟩
  have hRoot : AdjoinRoot.root p ∈ S := ⟨X k, (eval₂Hom_X' _ _ k).trans hk⟩
  have hBase (r : Polynomial R) : AdjoinRoot.of p r ∈ S := by
    induction r using Polynomial.induction_on' with
    | add a b ha hb => simpa only [map_add] using S.add_mem ha hb
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact S.mul_mem (hCoeffs a) (S.pow_mem hVar n)
  intro a
  refine AdjoinRoot.induction_on p (C := fun a => a ∈ S) a ?_
  intro r
  induction r using Polynomial.induction_on' with
  | add a b ha hb => simpa only [map_add] using S.add_mem ha hb
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C]
    exact S.mul_mem (hBase a) (S.pow_mem hRoot n)

variable (R : Type*) [CommRing R] (A B : R)

private def zValues : Fin 3 → zChartAlgebra A B :=
  ![AdjoinRoot.of (zChartPolynomial A B) Polynomial.X, AdjoinRoot.root (zChartPolynomial A B), 1]

private theorem zValues_equation :
    eval₂Hom (algebraMap R (zChartAlgebra A B)) (zValues R A B) (equation R A B) = 0 := by
  have h := zChartPolynomial_relation A B
  have h0 : zValues R A B 0 = AdjoinRoot.of (zChartPolynomial A B) Polynomial.X := rfl
  have h1 : zValues R A B 1 = AdjoinRoot.root (zChartPolynomial A B) := rfl
  have h2 : zValues R A B 2 = 1 := rfl
  rw [equation]
  simp only [map_sub, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X', h0, h1, h2, one_pow, mul_one]
  simp only [map_add, map_mul, map_pow] at h
  change _ = AdjoinRoot.of (zChartPolynomial A B) Polynomial.X ^ 3 +
    algebraMap R (zChartAlgebra A B) A * AdjoinRoot.of (zChartPolynomial A B) Polynomial.X +
    algebraMap R (zChartAlgebra A B) B at h
  linear_combination h

private def toZChart : zChartAlgebra A B →+* chartRing R A B 2 :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom (chartGround R A B 2) (chartCoordinate R A B 2 0))
    (chartCoordinate R A B 2 1) (by
      have h := chartEval_equation R A B 2
      simp only [equation, map_sub, map_mul, map_pow, chartEval_C, chartEval_X, chartCoordinate_self,
        one_pow, mul_one] at h
      simp only [zChartPolynomial, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_add, Polynomial.eval₂_mul]
      linear_combination h)

/-- The `Z = 1` chart ring is the actual monic quadratic algebra. -/
def zChartEquiv : chartRing R A B 2 ≃+* zChartAlgebra A B :=
  chartPresentation R A B 2 (algebraMap R _) (zValues R A B) rfl (zValues_equation R A B) (toZChart R A B)
    (by
      apply RingHom.ext
      intro r
      change toZChart R A B (AdjoinRoot.of (zChartPolynomial A B) (Polynomial.C r)) = chartGround R A B 2 r
      rw [toZChart, AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C])
    (by intro i; fin_cases i <;> simp [toZChart, zValues, AdjoinRoot.lift_of, AdjoinRoot.lift_root])
    (polynomialAdjoinRoot_eval_surjective (zChartPolynomial A B) (zValues R A B) 0 1 rfl rfl)

private def yValues : Fin 3 → yChartAlgebra A B :=
  ![AdjoinRoot.root (yChartPolynomial A B), 1, AdjoinRoot.of (yChartPolynomial A B) Polynomial.X]

private theorem yValues_equation :
    eval₂Hom (algebraMap R (yChartAlgebra A B)) (yValues R A B) (equation R A B) = 0 := by
  have h := yChartPolynomial_relation A B
  have h0 : yValues R A B 0 = AdjoinRoot.root (yChartPolynomial A B) := rfl
  have h1 : yValues R A B 1 = 1 := rfl
  have h2 : yValues R A B 2 = AdjoinRoot.of (yChartPolynomial A B) Polynomial.X := rfl
  rw [equation]
  simp only [map_sub, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X', h0, h1, h2, one_pow, one_mul]
  simp only [map_sub, map_mul, map_pow] at h
  change AdjoinRoot.root (yChartPolynomial A B) ^ 3 +
    (algebraMap R (yChartAlgebra A B) A * AdjoinRoot.of (yChartPolynomial A B) Polynomial.X ^ 2 *
      AdjoinRoot.root (yChartPolynomial A B) +
    (algebraMap R (yChartAlgebra A B) B * AdjoinRoot.of (yChartPolynomial A B) Polynomial.X ^ 3 -
      AdjoinRoot.of (yChartPolynomial A B) Polynomial.X)) = 0 at h
  linear_combination -h

private def toYChart : yChartAlgebra A B →+* chartRing R A B 1 :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom (chartGround R A B 1) (chartCoordinate R A B 1 2))
    (chartCoordinate R A B 1 0) (by
      have h := chartEval_equation R A B 1
      simp only [equation, map_sub, map_mul, map_pow, chartEval_C, chartEval_X, chartCoordinate_self,
        one_pow, one_mul] at h
      simp only [yChartPolynomial, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_sub]
      linear_combination -h)

/-- The actual marked `Y = 1` chart ring is the monic cubic algebra. -/
def yChartEquiv : chartRing R A B 1 ≃+* yChartAlgebra A B :=
  chartPresentation R A B 1 (algebraMap R _) (yValues R A B) rfl (yValues_equation R A B) (toYChart R A B)
    (by
      apply RingHom.ext
      intro r
      change toYChart R A B (AdjoinRoot.of (yChartPolynomial A B) (Polynomial.C r)) = chartGround R A B 1 r
      rw [toYChart, AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C])
    (by intro i; fin_cases i <;> simp [toYChart, yValues, AdjoinRoot.lift_of, AdjoinRoot.lift_root])
    (polynomialAdjoinRoot_eval_surjective (yChartPolynomial A B) (yValues R A B) 2 0 rfl rfl)

theorem yChartEquiv_evaluate_coordinate (i : Fin 3) : yChartEquiv R A B (chartCoordinate R A B 1 i) =
    (![AdjoinRoot.root (yChartPolynomial A B), 1, AdjoinRoot.of (yChartPolynomial A B) Polynomial.X] :
      Fin 3 → yChartAlgebra A B) i :=
  chartDehomogenize_coordinate R A B 1 _ _ rfl (yValues_equation R A B) i

/-- The genuine `Z` chart isomorphism retains the original ground map. -/
theorem zChartEquiv_ground (r : R) : zChartEquiv R A B (chartGround R A B 2 r) =
    algebraMap R (zChartAlgebra A B) r :=
  chartDehomogenize_ground R A B 2 _ _ rfl (zValues_equation R A B) r

/-- The genuine `Y` chart isomorphism retains the original ground map. -/
theorem yChartEquiv_ground (r : R) : yChartEquiv R A B (chartGround R A B 1 r) =
    algebraMap R (yChartAlgebra A B) r :=
  chartDehomogenize_ground R A B 1 _ _ rfl (yValues_equation R A B) r

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
