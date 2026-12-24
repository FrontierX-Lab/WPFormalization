import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSelectedSubdivision

/-! The target cutoff in the oriented subdivision factors out of the vertical integral. -/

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

theorem sequence_weight (n : ℕ) {y : RealModel e} (hy : y ∈ (A.sequence n).dom)
    (hp : (A.sequence n).share ((A.sequence n).fn y) ≠ 0) :
    ((A.sequence n).share ((A.sequence n).fn y) : ℝ) = v.realWeight (projection h y) := by
  by_cases h : ∃ i, A.code i = n
  · obtain ⟨i,rfl⟩ := h
    rw [A.entry] at hy hp ⊢
    exact A.weight i hy hp
  rw [A.missing n h] at hy
  exact hy.elim

end Blocks

def unweighted (h : e = d + 1) (V : FiniteCover Q M) (D : Subdivision e M N)
    (β : (realDiagram S).forms 2) (i : Fin M) (j : Fin N) (z : Column d) : ℝ := by
  classical
  exact
    let B := D.patch i j z.2.1
    let u := V.normalized S i
    {y | y ∈ B.dom ∧ B.share (B.fn y) ≠ 0}.indicator (fun x =>
      u.realWeight (B.fn x) *
      β.val u.target (B.fn x) (fun l => B.deriv x (vertical h l))) (coordinates h (z.1,z.2.2))

variable (hr : Regular F) (h : e = d + 1) (U : FiniteCover P N) (V : FiniteCover Q M)

theorem extract_weight (β : (realDiagram S).forms 2) (i : Fin M) (j : Fin N) (z : Column d) :
    verticalDensity h V (subdivision h U V hr) β i j z =
      unweighted h V (subdivision h U V hr) β i j z * (U.normalized R j).realWeight z.1 := by
  classical
  let B := (subdivision h U V hr).patch i j z.2.1
  let y := coordinates h (z.1,z.2.2)
  unfold verticalDensity unweighted
  dsimp only
  by_cases hy : y ∈ B.dom
  · rw [Set.indicator_of_mem hy]
    by_cases hp : B.share (B.fn y) ≠ 0
    · have hq : (B.share (B.fn y) : ℝ) = (U.normalized R j).realWeight (projection h y) :=
        (selection F h (V.normalized S i) (U.normalized R j)).sequence_weight _ hy hp
      rw [show projection h y = z.1 from projection_coordinates h (z.1,z.2.2)] at hq
      rw [Set.indicator_of_mem (show y ∈ {w | w ∈ B.dom ∧ B.share (B.fn w) ≠ 0}
        from ⟨hy,hp⟩),hq]
      ring
    · rw [Set.indicator_of_notMem (show y ∉ {w | w ∈ B.dom ∧ B.share (B.fn w) ≠ 0}
        from fun h => hp h.2),not_ne_iff.mp hp]
      simp
  · rw [Set.indicator_of_notMem hy,Set.indicator_of_notMem
      (show y ∉ {w | w ∈ B.dom ∧ B.share (B.fn w) ≠ 0} from fun h => hy h.1),zero_mul]

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
