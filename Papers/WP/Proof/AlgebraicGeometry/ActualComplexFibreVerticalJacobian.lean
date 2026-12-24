import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreVerticalChart
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreJacobianWedge

/-! The Jacobian along the last complex coordinate when the base is held fixed. -/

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



variable (h : e = d + 1)


def lastPair : RealModel e →L[ℝ] RealModel 1 :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (location h (.inr i))

theorem lastPair_coordinates (x : RealModel d) (w : RealModel 1) :
    lastPair h (coordinates h (x,w)) = w := funext (coordinates_right h x w)

theorem lastPair_vertical (i : Fin 2) :
    lastPair h (vertical h i) = Pi.basisFun ℝ (Fin 2) i := by
  funext j
  change Pi.basisFun ℝ (Fin (2 * e)) (location h (.inr i)) (location h (.inr j)) = _
  simp [Pi.basisFun_apply,Pi.single_apply]

theorem vertical_jacobian (L : RealModel e →L[ℝ] RealModel e)
    (hL : (projection h).comp L = projection h) :
    ((lastPair h).comp (L.comp (insertVertical h))).det = L.det := by
  let β := (FibreCharts.orientation 1).compContinuousLinearMap (lastPair h)
  have he := horizontal_wedge (show 2 + 2 * d = 2 * e by omega)
    (Pi.basisFun ℝ (Fin (2 * e))) L (projection h) (projection h) hL β
      (FibreCharts.orientation d)
  rw [vertical_top, vertical_top] at he
  have hb : β (vertical h) = 1 := by
    change FibreCharts.orientation 1 (fun i => lastPair h (vertical h i)) = 1
    simp_rw [lastPair_vertical]
    exact Module.Basis.det_self _
  rw [hb,mul_one] at he
  have ht := realTopForm_comp_basis (Pi.basisFun ℝ (Fin 2)) (FibreCharts.orientation 1)
    ((lastPair h).comp (L.comp (insertVertical h)))
  rw [show FibreCharts.orientation 1 (Pi.basisFun ℝ (Fin 2)) = 1 from
    Module.Basis.det_self _,mul_one (_ : ℝ)] at ht
  rw [← ht,← he]
  change FibreCharts.orientation 1 (fun i =>
    lastPair h (L (insertVertical h (Pi.basisFun ℝ (Fin 2) i)))) = _
  simp_rw [insert_basis]
  rfl

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
