import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSliceLabel

/-! The slice parameter has the prescribed two vertical basis vectors. -/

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

def insertVertical : RealModel 1 →L[ℝ] RealModel e :=
  ContinuousLinearMap.pi (fun k => Sum.elim
    (fun _ => 0) (fun j => ContinuousLinearMap.proj j) ((location h).symm k))

theorem insert_basis (j : Fin 2) :
    insertVertical h (Pi.basisFun ℝ (Fin 2) j) = vertical h j := by
  funext k
  obtain ⟨a,rfl⟩ := (location h).surjective k
  change (Sum.elim (fun _ : Fin (2 * d) => (0 : RealModel 1 →L[ℝ] ℝ))
    (fun l => ContinuousLinearMap.proj l) ((location h).symm (location h a)))
      (Pi.basisFun ℝ (Fin 2) j) =
        Pi.basisFun ℝ (Fin (2 * e)) (location h (.inr j)) (location h a)
  cases a <;> simp [Pi.basisFun_apply,Pi.single_apply]

theorem coordinates_left (x : RealModel d) (w : RealModel 1) (i : Fin (2 * d)) :
    coordinates h (x,w) (location h (.inl i)) = x i :=
  congrFun (projection_coordinates h (x,w)) i

theorem coordinates_right (x : RealModel d) (w : RealModel 1) (i : Fin 2) :
    coordinates h (x,w) (location h (.inr i)) = w i := by
  let E := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (2 * d) ⊕ Fin (2 * 1) => ℝ)
  exact MeasurableEquiv.piCongrLeft_apply_apply (location h) (β := fun _ => ℝ)
    (E.symm (x,w)) (.inr i)

theorem coordinates_affine (x : RealModel d) (w : RealModel 1) :
    coordinates h (x,w) = coordinates h (x,0) + insertVertical h w := by
  funext k
  obtain ⟨a,rfl⟩ := (location h).surjective k
  cases a with
  | inl i => simp [coordinates_left,insertVertical]
  | inr i => simp [coordinates_right,insertVertical]

theorem coordinates_deriv (x : RealModel d) (w : RealModel 1) :
    HasFDerivAt (fun a => coordinates h (x,a)) (insertVertical h) w := by
  rw [show (fun a => coordinates h (x,a)) = (fun a => coordinates h (x,0) +
    insertVertical h a) from funext (coordinates_affine h x)]
  exact (insertVertical h).hasFDerivAt.const_add (coordinates h (x,0))

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
