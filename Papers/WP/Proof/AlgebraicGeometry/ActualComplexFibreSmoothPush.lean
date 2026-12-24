import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeSquare
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Smooth dependence on the base for the full fibre energy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Relative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {h : E × ℂ → ℝ}

theorem push_smooth (hh : Test h) : ContDiff ℝ ∞ (push h) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing h with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact (show Differentiable ℝ (push h) from differentiable hh).continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨differentiable hh, by simp, fun w => ?_⟩
    have he : (fun y => fderiv ℝ (push h) y w) = push (dir (hor w) h) :=
      funext fun y => (push_horizontal y hh w).symm
    rw [he]
    exact ih (hh.partialD _)

variable {ι : Type} [Fintype ι] {J : E →L[ℝ] E} {x : E}
    (C : Cover ι J x) (f : Field C) (A : Curvature C)

theorem Cover.value_smooth : ContDiff ℝ ∞ (C.value f A) := by
  unfold value
  rw [show (∑ i, push (C.term f A i)) = fun y => ∑ i, push (C.term f A i) y from
    funext fun _ => Finset.sum_apply _ _ _]
  exact ContDiff.sum fun i _ => push_smooth (C.term_test f A i)

theorem Cover.height_smooth (r : Field C) (hJ : ∀ w, J (J w) = -w) :
    ContDiff ℝ ∞ (C.height f A r hJ) :=
  (C.value_smooth f A).add (C.value_smooth r (Curvature.correction hJ A f))

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
