import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreIntegralDerivative
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smooth compactly supported scalar coefficients of forms on product boxes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def dir (a : E) (f : E → ℝ) (x : E) := fderiv ℝ f x a

structure Test (f : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

namespace Test

variable {f g : E → ℝ} (h : Test f)

theorem add (h : Test f) (hg : Test g) : Test (f + g) :=
  ⟨h.smooth.add hg.smooth, h.compact.add hg.compact⟩

theorem sub (h : Test f) (hg : Test g) : Test (f - g) :=
  ⟨h.smooth.sub hg.smooth, h.compact.sub hg.compact⟩

theorem scale (h : Test f) (c : ℝ) : Test (fun x => c * f x) :=
  ⟨contDiff_const.mul h.smooth, h.compact.comp_left (g := (c * ·)) (mul_zero _)⟩

theorem partialD (h : Test f) (a : E) : Test (dir a f) := by
  refine ⟨?_, h.compact.fderiv_apply ℝ a⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := h.smooth.contDiffAt.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ a).contDiff.contDiffAt.comp x hd

end Test

variable {f g : E × ℂ → ℝ} (x : E)

theorem push_add (h : Test f) (j : Test g) : push (f + g) x = push f x + push g x :=
  integral_add (integrable x h.smooth.continuous h.compact)
    (integrable x j.smooth.continuous j.compact)

theorem push_sub (h : Test f) (j : Test g) : push (f - g) x = push f x - push g x :=
  integral_sub (integrable x h.smooth.continuous h.compact)
    (integrable x j.smooth.continuous j.compact)

theorem push_horizontal (h : Test f) (u : E) :
    push (dir (u, (0 : ℂ)) f) x = dir u (push f) x :=
  (commute h.smooth h.compact x u 0).symm

theorem push_vertical (h : Test f) (v : ℂ) : push (dir ((0 : E), v) f) x = 0 := by
  exact (commute h.smooth h.compact x 0 v).symm.trans (map_zero _)

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
