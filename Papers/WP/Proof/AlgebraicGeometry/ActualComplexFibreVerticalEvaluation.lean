import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreVerticalShuffle
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreOrientation

/-! No sign or degree factor occurs when the horizontal top tensor consumes the
first coordinates and the real and imaginary fibre directions come last. -/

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

variable {d e : ℕ}

def adaptedBasis (h : e = d + 1) (i : Fin (2 * d + 2)) : RealModel e :=
  Pi.basisFun ℝ (Fin (2 * e)) (Fin.cast (by omega) i)

def location (h : e = d + 1) : Fin (2 * d) ⊕ Fin 2 ≃ Fin (2 * e) :=
  finSumFinEquiv.trans (finCongr (by omega))

def vertical (h : e = d + 1) (j : Fin 2) : RealModel e :=
  adaptedBasis h (finSumFinEquiv (.inr j))

variable (h : e = d + 1)

theorem proj_first (i : Fin (2 * d)) :
    projection h (adaptedBasis h (finSumFinEquiv (.inl i))) =
      Pi.basisFun ℝ (Fin (2 * d)) i := by
  funext j
  change Pi.basisFun ℝ (Fin (2 * e)) (location h (.inl i)) (location h (.inl j)) = _
  simp [Pi.basisFun_apply, Pi.single_apply]

theorem proj_last (j : Fin 2) : projection h (vertical h j) = 0 := by
  funext i
  change Pi.basisFun ℝ (Fin (2 * e)) (location h (.inr j)) (location h (.inl i)) = 0
  simp [Pi.basisFun_apply]

theorem top_vertical (β : OpenSmoothChartArrows.ModelForm (RealModel e) 2) :
    actualRealContinuousWedge (2 * d) 2
      ((FibreCharts.orientation d).compContinuousLinearMap (projection h)) β
      (adaptedBasis h) = β (vertical h) := by
  rw [vertical_wedge (projection h) _ _ _ (proj_last h)]
  have ha : (fun i => projection h (adaptedBasis h (finSumFinEquiv (.inl i)))) =
      Pi.basisFun ℝ (Fin (2 * d)) := funext (proj_first h)
  have he : FibreCharts.orientation d (Pi.basisFun ℝ (Fin (2 * d))) = 1 :=
    Module.Basis.det_self _
  rw [ha, he, one_mul]
  rfl

private theorem eval_cast {a b c : ℕ} (ha : a = c) (hb : b = c) (hab : a = b)
    (β : OpenSmoothChartArrows.ModelForm (Fin c → ℝ) a) :
    β (fun i => Pi.basisFun ℝ (Fin c) (Fin.cast ha i)) =
      (hab ▸ β : OpenSmoothChartArrows.ModelForm (Fin c → ℝ) b)
        (fun i => Pi.basisFun ℝ (Fin c) (Fin.cast hb i)) := by
  subst a b
  rfl

theorem vertical_top (β : OpenSmoothChartArrows.ModelForm (RealModel e) 2) :
    actualRealContinuousWedge 2 (2 * d) β
      ((FibreCharts.orientation d).compContinuousLinearMap (projection h))
      (fun i => Pi.basisFun ℝ (Fin (2 * e)) (Fin.cast (by omega) i)) = β (vertical h) := by
  let a := (FibreCharts.orientation d).compContinuousLinearMap (projection h)
  have he := actualRealContinuousWedge_comm β a
  have hs : (-1 : ℤˣ) ^ (2 * d * 2) = 1 := by
    rw [mul_assoc, pow_mul, neg_one_sq, one_pow]
  rw [hs, one_smul] at he
  rw [eval_cast _ (show 2 * d + 2 = 2 * e by omega) (Nat.add_comm 2 (2 * d)), he]
  exact top_vertical h β

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
