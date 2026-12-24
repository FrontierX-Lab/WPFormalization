import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreVanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreVerticalEvaluation

/-! Vertical contraction of a four-form is uniquely detected by its coordinates with the
last two arguments equal to the two real fibre vectors. -/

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

def fibreProjection : RealModel e →L[ℝ] RealModel 1 :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (location h (.inr i))

theorem fibre_last (i : Fin 2) :
    fibreProjection h (vertical h i) = Pi.basisFun ℝ (Fin 2) i := by
  funext j
  change Pi.basisFun ℝ (Fin (2 * e)) (location h (.inr i)) (location h (.inr j)) = _
  simp [Pi.basisFun_apply, Pi.single_apply]

theorem last_ne : vertical h 0 ≠ vertical h 1 := by
  intro he
  have ha := congrArg (fibreProjection h) he
  rw [fibre_last, fibre_last] at ha
  exact (by decide : (0 : Fin 2) ≠ 1) ((Pi.basisFun ℝ (Fin 2)).injective ha)

def area : OpenSmoothChartArrows.ModelForm (RealModel e) 2 :=
  (FibreCharts.orientation 1).compContinuousLinearMap (fibreProjection h)

theorem area_unit : area h (vertical h) = 1 := by
  have he : fibreProjection h ∘ vertical h = Pi.basisFun ℝ (Fin 2) := funext (fibre_last h)
  change FibreCharts.orientation 1 (fibreProjection h ∘ vertical h) = 1
  rw [he]
  exact Module.Basis.det_self _

theorem area_contraction (γ : OpenSmoothChartArrows.ModelForm (RealModel d) 2)
    (u v : RealModel e) :
    actualRealContinuousWedge 2 2 (area h) (γ.compContinuousLinearMap (projection h))
      ![u, v, vertical h 0, vertical h 1] = γ ![projection h u, projection h v] := by
  let w : Fin 4 → RealModel e := ![u, v, vertical h 0, vertical h 1]
  let α := γ.compContinuousLinearMap (projection h)
  have hm : actualRealContinuousWedge 2 2 (area h) α =
      actualRealContinuousWedge 2 2 α (area h) := by
    have he := actualRealContinuousWedge_comm (area h) α
    norm_num at he
    exact he
  have hv : (fun j : Fin 2 => w (finSumFinEquiv (Sum.inr j : Fin 2 ⊕ Fin 2))) = vertical h := by
    funext j
    fin_cases j <;> rfl
  have hu : (fun i : Fin 2 =>
      projection h (w (finSumFinEquiv (Sum.inl i : Fin 2 ⊕ Fin 2)))) =
      ![projection h u, projection h v] := by
    funext i
    fin_cases i <;> rfl
  change actualRealContinuousWedge 2 2 (area h) α w = _
  rw [hm, vertical_wedge (projection h) γ (area h) w
    (fun j => (congrArg (projection h) (congrFun hv j)).trans (proj_last h j)),
    hu, hv, area_unit, mul_one]

theorem vertical_in_basis (he : 4 + q = 2 * e) (i : Fin 2) :
    vertical h i ∈ Set.range ((fun j => Pi.basisFun ℝ (Fin (2 * e)) (Fin.cast he j)) ∘
      (finSumFinEquiv : Fin 4 ⊕ Fin q ≃ Fin (4 + q))) := by
  refine ⟨finSumFinEquiv.symm (Fin.cast he.symm (location h (.inr i))), ?_⟩
  simp only [Function.comp_apply, Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_refl]
  rfl

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
