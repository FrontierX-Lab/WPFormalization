import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreMixedSheets

/-! The square on an active sheet is the square of the pulled two-form. -/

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



variable (hr : Regular F) (h : e = d + 1) (U : FiniteCover P N) (V : FiniteCover Q M)
    (β : (realDiagram S).forms 4) (i : Fin M) (j : Fin N) (x : RealModel d)

local notation "A" => selection F h (V.normalized S i) (U.normalized R j)


variable (a b : Fin (2 * d))


variable (α : (realDiagram S).forms 2)
    (l : (selection F h (V.normalized S i) (U.normalized R j)).Item) (w : RealModel 1)

local notation "v" => (V.normalized S i)


def pulledTwo :=
  (α.val (v).target ((A).slice x l w)).compContinuousLinearMap
    (((A).part l).deriv (coordinates h (x,w)))

theorem sheet_square (hw : w ∈ (A).active x l) :
    let η := pulledTwo (F := F) h U V i j x α l w
    sheet hr h U V ((realDiagram S).wedge α α) i j x a b l w =
      (v).realWeight ((A).slice x l w) *
      actualRealContinuousWedge 2 2 η η
        ![horizontal h a,horizontal h b,vertical h 0,vertical h 1] := by
  intro η
  rw [scan_sheet,scan,Set.indicator_of_mem (show coordinates h (x,w) ∈
    {y | y ∈ ((A).part l).dom ∧ ((A).part l).share (((A).part l).fn y) ≠ 0} from hw)]
  unfold η pulledTwo
  rw [actualRealContinuousWedge_compContinuousLinearMap]
  rfl

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
