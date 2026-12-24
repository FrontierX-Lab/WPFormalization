import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSheetShares

/-! Each positive branch occurs exactly once, with its correct target weight. -/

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

theorem no_repeat (i j : A.Item) {x : RealModel e}
    (hi : (A.part i).share x ≠ 0) (hj : (A.part j).share x ≠ 0)
    (hij : A.location i x = A.location j x) : i = j := by
  obtain ⟨p,a⟩ := i
  obtain ⟨q,b⟩ := j
  have hp : x ∈ A.cell p := A.in_cell _ hi
  have hq : x ∈ A.cell q := A.in_cell _ hj
  have he : p = q := by
    by_contra hn
    exact Set.disjoint_left.mp (A.disjoint hn) hp hq
  subst q
  have : a = b := (A.valid p x hp).2.1 hij
  rw [this]

theorem unique_lift {x : RealModel e} (hx : x ∈ Function.support u.realWeight)
    (hs : Function.Surjective (fderiv ℝ (F.onChart u.target) x))
    (b : Values R (F.onIndex u.target) v.target)
    (hb : b ∈ Fibre R (F.onIndex u.target) v.target (complexify d (F.onChart u.target x))
      v.support) (hw : v.weight b.1 ≠ 0) :
    ∃! i : A.Item, (A.part i).share x ≠ 0 ∧ A.location i x = b := by
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (A.cover x hx hs)
  obtain ⟨a,rfl⟩ := (A.valid n x hn).2.2.1 b hb
  let i : A.Item := ⟨n,a⟩
  have hp : (A.part i).share x ≠ 0 := by
    rw [A.weight_of_mem i hn]
    apply ne_of_gt
    apply Real.toNNReal_pos.mpr
    rw [SheetKey.first] at hw
    exact lt_of_le_of_ne (v.nonneg _) (Ne.symm hw)
  refine ⟨i,⟨hp,rfl⟩,?_⟩
  exact fun j hj => A.no_repeat j i hj.1 hp hj.2

theorem total {x : RealModel e}
    (hs : x ∈ Function.support u.realWeight →
      Function.Surjective (fderiv ℝ (F.onChart u.target) x)) :
    (∑' i, ((A.part i).share x : ℝ≥0∞)) =
      (Function.support u.realWeight).indicator (shareAt F u v) x := by
  classical
  refine (ENNReal.tsum_sigma (f := fun n (a : (A.packet n).I) =>
    ((A.part ⟨n,a⟩).share x : ℝ≥0∞))).trans ?_
  by_cases hx : x ∈ Function.support u.realWeight
  · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (A.cover x hx (hs hx))
    rw [Set.indicator_of_mem hx,tsum_eq_single n]
    · simpa only [part,Patch.restrict,Set.indicator_of_mem hn] using
        (A.valid n x hn).2.2.2.2
    intro j hj
    have hne : x ∉ A.cell j := fun h => Set.disjoint_left.mp (A.disjoint hj) h hn
    simp [part,Patch.restrict,Set.indicator_of_notMem hne]
  · have hh (n) : x ∉ A.cell n := fun h => hx (A.inside n h)
    simp [part,Patch.restrict,Set.indicator_of_notMem hx,Set.indicator_of_notMem (hh _)]

end Blocks

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
