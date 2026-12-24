import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSheetSequence

/-! An oriented subdivision retaining its comparison data. -/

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



def selection (F : LocalMap (realDiagram S) (realDiagram R)) (h : e = d + 1)
    (u : Cutoff Q) (v : Cutoff P) : Blocks F h u v :=
  Classical.choice (blocks F h u v)

variable (hr : Regular F) (h : e = d + 1) (U : FiniteCover P N) (V : FiniteCover Q M)

def subdivision (hr : Regular F) : Subdivision e M N := by
  let A := fun i j => selection F h (V.normalized S i) (U.normalized R j)
  let b := fun i j => (A i j).sequence
  have ha (i j) := (A i j).regular_sum hr
  let s (i : Fin M) := Function.support (V.normalized S i).realWeight
  have hm (i : Fin M) : MeasurableSet (s i) :=
    (isOpen_ne_fun (V.normalized S i).smoothReal.continuous
      (continuous_const (y := (0 : ℝ)))).measurableSet
  have hp (i : Fin M) : ∀ᵐ x, (∑ j, ∑' k, ((b i j k).share x : ℝ≥0∞)) =
      (s i).indicator (1 : RealModel e → ℝ≥0∞) x := by
    filter_upwards [ae_all_iff.mpr (ha i)] with x hx
    dsimp only [b]
    simp_rw [hx]
    by_cases hs : x ∈ s i
    · simp only [s] at hs ⊢
      simp only [Set.indicator_of_mem hs,Pi.one_apply]
      exact target_sum F _ U x hs
    · simp only [s] at hs ⊢
      simp [Set.indicator_of_notMem hs]
  exact ⟨s,hm,b,hp⟩

theorem selected_aligned :
    Aligned F U V (subdivision h U V hr) h := by
  refine ⟨fun _ => Set.Subset.rfl,?_⟩
  intro i j k x hx _
  exact ((selection F h (V.normalized S i) (U.normalized R j)).branch k x hx).2

theorem selected_oriented :
    Oriented (subdivision h U V hr) := by
  intro i j k x hx
  exact ((selection F h (V.normalized S i) (U.normalized R j)).branch k x hx).1

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
