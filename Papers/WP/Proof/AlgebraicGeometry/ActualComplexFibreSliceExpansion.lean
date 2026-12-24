import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreParameterIntegral

/-! Reindex the vertical sum by the actual sheets, with each support restriction explicit. -/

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
    (β : (realDiagram S).forms 2) (i : Fin M) (j : Fin N) (x : RealModel d)

local notation "A" => selection F h (V.normalized S i) (U.normalized R j)

def contribution (u : Cutoff Q) (B : Patch e) (w : RealModel 1) :=
  {y | y ∈ B.dom ∧ B.share (B.fn y) ≠ 0}.indicator (fun t =>
    u.realWeight (B.fn t) *
    β.val u.target (B.fn t) (fun l => B.deriv t (vertical h l))) (coordinates h (x,w))

theorem read_sheet (l : (A).Item) (w : RealModel 1) :
    unweighted h V (subdivision h U V hr) β i j (x,(A).code l,w) =
      (A).integrand β x l w := by
  let b := A
  change contribution h β x (V.normalized S i) (b.sequence (b.code l)) w = b.integrand β x l w
  rw [b.entry,contribution,Blocks.integrand]
  by_cases hw : w ∈ b.active x l
  · rw [Set.indicator_of_mem hw,Set.indicator_of_mem
      (show coordinates h (x,w) ∈ {y | y ∈ (b.part l).dom ∧
        (b.part l).share ((b.part l).fn y) ≠ 0} from hw)]
    unfold Blocks.pull
    simp_rw [b.basis_vector hw]
    rfl
  · rw [Set.indicator_of_notMem hw,Set.indicator_of_notMem
      (show coordinates h (x,w) ∉ {y | y ∈ (b.part l).dom ∧
        (b.part l).share ((b.part l).fn y) ≠ 0} from hw)]

theorem sum_sheets (hi : ∀ l, Integrable ((A).integrand β x l))
    (hs : Summable fun l => ∫ w, ‖(A).integrand β x l w‖) :
    (∫ y, unweighted h V (subdivision h U V hr) β i j (x,y) ∂parameterMeasure) =
      ∑' l, ∫ w, (A).integrand β x l w := by
  let b := A
  refine (sum_on_indices b.code b.code_injective
    (fun y => unweighted h V (subdivision h U V hr) β i j (x,y)) (b.integrand β x)
    (read_sheet hr h U V β i j x) ?_ hi hs).2
  intro n hn w
  change contribution h β x (V.normalized S i) (b.sequence n) w = 0
  rw [b.missing n hn]
  simp [contribution,Patch.empty]

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
