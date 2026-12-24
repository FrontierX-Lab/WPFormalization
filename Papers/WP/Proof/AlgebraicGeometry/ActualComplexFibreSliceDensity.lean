import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreVerticalChart

/-! On each contributing piece, the vertical integrand is an actual pullback of the two-form. -/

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



namespace Blocks
variable {u : Cutoff Q} {v : Cutoff P} (A : Blocks F h u v)

variable {x : RealModel d} {i : A.Item} {w : RealModel 1}

theorem slice_deriv (hw : w ∈ A.active x i) :
    HasFDerivAt (A.slice x i)
      (((A.part i).deriv (coordinates h (x,w))).comp (insertVertical h)) w :=
  (((A.part i).differentiable _ hw.1).hasFDerivAt (A.labelled i _ hw.1).2.1).comp w
    (coordinates_deriv h x w)

theorem basis_vector (hw : w ∈ A.active x i) (j : Fin 2) :
    fderiv ℝ (A.slice x i) w (Pi.basisFun ℝ (Fin 2) j) =
      (A.part i).deriv (coordinates h (x,w)) (vertical h j) := by
  rw [(A.slice_deriv hw).fderiv,ContinuousLinearMap.comp_apply,insert_basis]

theorem local_projection (hw : w ∈ A.active x i) :
    ∀ᶠ t in 𝓝 w, (A.key i).move (F.onChart u.target (A.slice x i t)) = x := by
  have hc := (coordinates_deriv h x w).continuousAt
  filter_upwards [hc.eventually (A.labelled i _ hw.1).2.2.2] with t ht
  exact ht.trans (projection_coordinates h (x,t))

def pull (β : (realDiagram S).forms 2) (x : RealModel d) (i : A.Item) (w : RealModel 1) :=
  β.val u.target (A.slice x i w)
    (fun j : Fin 2 => fderiv ℝ (A.slice x i) w (Pi.basisFun ℝ (Fin 2) j))

def integrand (β : (realDiagram S).forms 2) (x : RealModel d) (i : A.Item) :=
  (A.active x i).indicator (fun w => u.realWeight (A.slice x i w) * A.pull β x i w)

end Blocks

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
