import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSelectedSheets

/-! Track the actual comparison point and weight for every sheet. -/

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

abbrev Item := Σ n, (A.packet n).I

instance countable : Countable A.Item := by
  let _ : ∀ n, Fintype (A.packet n).I := fun n => (A.packet n).finite
  unfold Item
  infer_instance

def key (i : A.Item) := (A.packet i.1).tag i.2

def part (i : A.Item) :=
  ((A.packet i.1).patch i.2).restrict (A.cell i.1) (A.measurable i.1)

theorem labelled (i : A.Item) : follows F h u v (A.key i) (A.part i) :=
  (A.packet i.1).follows i.2

def location (i : A.Item) (x : RealModel e) := (A.key i).value (F.onChart u.target x)

theorem in_cell (i : A.Item) {x : RealModel e} (hp : (A.part i).share x ≠ 0) :
    x ∈ A.cell i.1 := by
  by_contra ht
  exact hp (Set.indicator_of_notMem ht _)

theorem weight_of_mem (i : A.Item) {x : RealModel e} (hx : x ∈ A.cell i.1) :
    (A.part i).share x = (v.realWeight ((A.key i).move (F.onChart u.target x))).toNNReal := by
  rw [part,Patch.restrict]
  exact (Set.indicator_of_mem hx _).trans ((A.valid _ _ hx).2.2.2.1 i.2)

theorem weight (i : A.Item) {y : RealModel e} (hy : y ∈ (A.part i).dom)
    (hp : (A.part i).share ((A.part i).fn y) ≠ 0) :
    ((A.part i).share ((A.part i).fn y) : ℝ) = v.realWeight (projection h y) := by
  have ht := (A.labelled i y hy).2.2.2.eq_of_nhds
  rw [A.weight_of_mem i (A.in_cell i hp),ht]
  exact Real.coe_toNNReal _ (v.nonneg _)

theorem location_mem (i : A.Item) {x : RealModel e} (hp : (A.part i).share x ≠ 0) :
    A.location i x ∈ Fibre R (F.onIndex u.target) v.target
      (complexify d (F.onChart u.target x)) v.support := by
  have hx := A.in_cell i hp
  apply (A.key i).belongs ((A.valid _ _ hx).1 i.2)
  intro h0
  exact hp (by rw [A.weight_of_mem i hx,h0,Real.toNNReal_zero])

end Blocks

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
