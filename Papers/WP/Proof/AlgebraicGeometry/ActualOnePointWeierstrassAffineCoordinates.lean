import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassChartPresentation
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassAffineUnitWeights

/-! The two original physical coordinates in the monic affine short chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MvPolynomial

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

theorem zChartEquiv_coordinate_overRing (R : Type) [CommRing R] (a b : R) (i : Fin 3) :
    zChartEquiv R a b (chartCoordinate R a b 2 i) =
      (![zChartAlgebraX a b, zChartAlgebraY a b, 1] : Fin 3 → zChartAlgebra a b) i := by
  let v : Fin 3 → zChartAlgebra a b := ![zChartAlgebraX a b, zChartAlgebraY a b, 1]
  have h0 : v 0 = zChartAlgebraX a b := rfl
  have h1 : v 1 = zChartAlgebraY a b := rfl
  have h2 : v 2 = 1 := rfl
  have hEval : eval₂Hom (algebraMap R (zChartAlgebra a b)) v (equation R a b) = 0 := by
    have h := zChartPolynomial_relation a b
    rw [equation]
    simp only [map_sub, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X', h0, h1, h2, one_pow, mul_one]
    simp only [map_add, map_mul, map_pow] at h
    change _ = zChartAlgebraX a b ^ 3 +
      algebraMap R (zChartAlgebra a b) a * zChartAlgebraX a b +
      algebraMap R (zChartAlgebra a b) b at h
    linear_combination h
  exact chartDehomogenize_coordinate R a b 2 (algebraMap R _) v h2 hEval i

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
