import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetProduct

/-! Vertical and horizontal tests for the chartwise pushforward. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch
open Forget

variable {g n r k d e M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family r k}
    {P : Pieces Y d} {Q : Pieces Z e} {R : P.Pairs} {S : Q.Pairs}
    {F : LocalMap (realDiagram S) (realDiagram R)}
    {U : FiniteCover P N} {V : FiniteCover Q M}
    {D : Subdivision e M N} {h : e = d + 1}


namespace Aligned

variable (J : Aligned F U V D h) {p q : ℕ}



theorem local_smul (h : e = d + 1) (V : FiniteCover Q M) (D : Subdivision e M N)
    (hp : p + q = 2 * e) (β : (realDiagram S).forms p)
    (i : Fin M) (j : Fin N) (z : Column d)
    (A : OpenSmoothChartArrows.ModelForm (RealModel d) q) (a : ℝ) :
    localDensity h V D hp β i j z (a • A) = a * localDensity h V D hp β i j z A := by
  have he : (a • A).compContinuousLinearMap (projection h) =
      a • A.compContinuousLinearMap (projection h) := by
    ext
    rfl
  unfold localDensity
  dsimp only
  by_cases hx : coordinates h (z.1,z.2.2) ∈ (D.patch i j z.2.1).dom
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,he,map_smul,
      ContinuousAlternatingMap.smul_apply,smul_eq_mul]
    ring
  rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hx,mul_zero]

theorem local_top (h : e = d + 1) (V : FiniteCover Q M) (D : Subdivision e M N)
    (β : (realDiagram S).forms 2) (i : Fin M) (j : Fin N) (z : Column d)
    (A : OpenSmoothChartArrows.ModelForm (RealModel d) (2 * d)) :
    localDensity h V D (by omega) β i j z A =
      A (Pi.basisFun ℝ (Fin (2 * d))) * verticalDensity h V D β i j z := by
  conv_lhs => rw [FibreCharts.top_tensor A]
  rw [local_smul,vertical_formula]

end Aligned

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
