import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreMixedVector
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSliceExpansion

/-! Restrict the mixed coefficient to each active sheet. -/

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

local notation "c" => coefficient hr h U V β j x i a b


def sheet (l : (A).Item) (w : RealModel 1) := c ((A).code l,w)

def scan (u : Cutoff Q) (B : Patch e) (w : RealModel 1) :=
  mixed h ({y | y ∈ B.dom ∧ B.share (B.fn y) ≠ 0}.indicator (fun t =>
    u.realWeight (B.fn t) •
    (β.val u.target (B.fn t)).compContinuousLinearMap (B.deriv t))
    (coordinates h (x,w))) (a,b)

theorem scan_sheet (l : (A).Item) (w : RealModel 1) :
    sheet hr h U V β i j x a b l w = scan h β x a b (V.normalized S i) ((A).part l) w := by
  change scan h β x a b (V.normalized S i) ((A).sequence ((A).code l)) w = _
  rw [(A).entry]

theorem sheet_zero (l : (A).Item) (w : RealModel 1) (hw : w ∉ (A).active x l) :
    sheet hr h U V β i j x a b l w = 0 := by
  rw [scan_sheet,scan,Set.indicator_of_notMem (show coordinates h (x,w) ∉
    {y | y ∈ ((A).part l).dom ∧ ((A).part l).share (((A).part l).fn y) ≠ 0} from hw)]
  simp

theorem scan_sum (hi : ∀ l, Integrable (sheet hr h U V β i j x a b l))
    (hs : Summable fun l => ∫ w, ‖sheet hr h U V β i j x a b l w‖) :
    Integrable c parameterMeasure ∧
    (∫ y, c y ∂parameterMeasure) = ∑' l, ∫ w, sheet hr h U V β i j x a b l w := by
  refine sum_on_indices (A).code (A).code_injective c (sheet hr h U V β i j x a b)
    (fun _ _ => rfl) ?_ hi hs
  intro t ht w
  change scan h β x a b (V.normalized S i) ((A).sequence t) w = 0
  rw [(A).missing t ht]
  simp [scan,Patch.empty]

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
