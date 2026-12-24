import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRows
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetHorizontal

/-! A countable product decomposition with the base chart weights prescribed by the atlas. -/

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


theorem from_rows
    (H : ∀ i j, local_rows F h (V.normalized S i) (U.normalized R j)) :
    ∃ B : Subdivision e M N, Aligned F U V B h ∧ Oriented B := by
  choose b hb ha using fun i j => row _ _ _ _ (H i j)
  let s (i : Fin M) := Function.support (V.normalized S i).realWeight
  have hm (i : Fin M) : MeasurableSet (s i) :=
    (isOpen_ne_fun (V.normalized S i).smoothReal.continuous
      (continuous_const (y := (0 : ℝ)))).measurableSet
  have hp (i : Fin M) : ∀ᵐ x, (∑ j, ∑' k, ((b i j k).share x : ℝ≥0∞)) =
      (s i).indicator (1 : RealModel e → ℝ≥0∞) x := by
    filter_upwards [ae_all_iff.mpr (ha i)] with x hx
    simp_rw [hx]
    by_cases hs : x ∈ s i
    · simp only [s] at hs ⊢
      simp only [Set.indicator_of_mem hs,Pi.one_apply]
      exact target_sum F _ U x hs
    · simp only [s] at hs ⊢
      simp [Set.indicator_of_notMem hs]
  exact ⟨⟨s,hm,b,hp⟩,⟨fun _ => Set.Subset.rfl,fun i j k x hx _ => (hb i j k x hx).2⟩,
    fun i j k x hx => (hb i j k x hx).1⟩
end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
