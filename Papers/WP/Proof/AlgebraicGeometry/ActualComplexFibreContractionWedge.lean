import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreContraction

/-! Composing vertical contraction with horizontal cup product agrees with the original
shuffle wedge, including the orientation for arbitrary-dimensional base charts. -/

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

open scoped TensorProduct
open Equiv

variable {d e q : ℕ} (h : e = d + 1)

private theorem shift {a b c : ℕ} (ha : a = c) (hb : b = c) (hab : a = b)
    (β : OpenSmoothChartArrows.ModelForm (Fin c → ℝ) a) :
    β (fun i => Pi.basisFun ℝ (Fin c) (Fin.cast ha i)) =
      (hab ▸ β : OpenSmoothChartArrows.ModelForm (Fin c → ℝ) b)
        (fun i => Pi.basisFun ℝ (Fin c) (Fin.cast hb i)) := by
  subst a b
  rfl

theorem area_top (hq : q = 2 * d) (he : 2 + q = 2 * e)
    (α : OpenSmoothChartArrows.ModelForm (RealModel d) q) :
    actualRealContinuousWedge 2 q (area h) (α.compContinuousLinearMap (projection h))
        (fun i => Pi.basisFun ℝ (Fin (2 * e)) (Fin.cast he i)) =
      α (fun i => Pi.basisFun ℝ (Fin (2 * d)) (Fin.cast hq i)) := by
  subst q
  let a := α (Pi.basisFun ℝ (Fin (2 * d)))
  have ha : α.compContinuousLinearMap (projection h) =
      a • (FibreCharts.orientation d).compContinuousLinearMap (projection h) := by
    conv_lhs => rw [FibreCharts.top_tensor α]
    exact ContinuousAlternatingMap.ext (fun _ => rfl)
  rw [ha, map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    vertical_top h, area_unit, mul_one]
  rfl

theorem projected_square (hd : 2 + q = 2 * d) (he : 4 + q = 2 * e)
    (β : OpenSmoothChartArrows.ModelForm (RealModel e) 4)
    (γ : OpenSmoothChartArrows.ModelForm (RealModel d) 2)
    (hc : ∀ u v, β ![u, v, vertical h 0, vertical h 1] = γ ![projection h u, projection h v])
    (α : OpenSmoothChartArrows.ModelForm (RealModel d) q) :
    actualRealContinuousWedge 4 q β (α.compContinuousLinearMap (projection h))
        (fun i => Pi.basisFun ℝ (Fin (2 * e)) (Fin.cast he i)) =
    actualRealContinuousWedge 2 q γ α
        (fun i => Pi.basisFun ℝ (Fin (2 * d)) (Fin.cast hd i)) := by
  let w := fun i => Pi.basisFun ℝ (Fin (2 * e)) (Fin.cast he i)
  let a := α.compContinuousLinearMap (projection h)
  let b := γ.compContinuousLinearMap (projection h)
  let δ := actualRealContinuousWedge 2 2 (area h) b
  have hb (u v : RealModel e) :
      (β - δ).toAlternatingMap ![u, v, vertical h 0, vertical h 1] = 0 :=
    sub_eq_zero.mpr ((hc u v).trans (area_contraction h γ u v).symm)
  have hz : actualRealContinuousWedge 4 q (β - δ) a w = 0 := by
    change LinearMap.mul' ℝ ℝ
      (((β - δ).toAlternatingMap.domCoprod
        (α.toAlternatingMap.compLinearMap (projection h).toLinearMap)) (w ∘ finSumFinEquiv)) = 0
    rw [vanish_tensor _ _ _ _ (vertical_in_basis h he 0) (vertical_in_basis h he 1)
      (last_ne h) (proj_last h 0) (proj_last h 1) hb, map_zero]
  rw [map_sub, _root_.sub_apply, ContinuousAlternatingMap.sub_apply] at hz
  refine (sub_eq_zero.mp hz).trans ?_
  have h' : 2 + (2 + q) = 2 * e := by omega
  unfold δ a b w
  rw [shift he h' (Nat.add_assoc 2 2 q), actualRealContinuousWedge_assoc
    (area h) (γ.compContinuousLinearMap (projection h)) (α.compContinuousLinearMap (projection h)),
    actualRealContinuousWedge_compContinuousLinearMap]
  exact area_top h hd h' _

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
