import Mathlib.Tactic.LinearCombination
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreHessianCommute

/-! The product rule for the normalized complex differential of a closed
form of type (1,1), stated on constant tangent vectors. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Closed (J : E → E) (A : Two E) : Prop where
  smooth : ∀ u v, ContDiff ℝ ∞ (A u v)
  type : ∀ u v, A (J u) (J v) = A u v
  closed : ∀ u v w x, dir u (A v w) x - dir v (A u w) x + dir w (A u v) x = 0

variable {J : E → E} {A : Two E} {f g : E → ℝ}

def mult (f : E → ℝ) (A : Two E) : Two E := fun u v => f * A u v

def dc1 (J : E → E) (f : E → ℝ) (u : E) (x : E) :=
  (4 * π)⁻¹ * dir (J u) f x

def oneTwo (G : E → E → ℝ) (A : Two E) : Three E :=
  fun u v w => G u * A v w - G v * A u w + G w * A u v

def twoTwo (B A : Two E) (u v a b x : E) : ℝ :=
  B u v x * A a b x - B u a x * A v b x + B u b x * A v a x +
    B v a x * A u b x - B v b x * A u a x + B a b x * A u v x

theorem smooth_dir (hf : ContDiff ℝ ∞ f) (u : E) : ContDiff ℝ ∞ (dir u f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.contDiffAt.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ u).contDiff.contDiffAt.comp x hd

theorem dir_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (u x : E) :
    dir u (f * g) x = dir u f x * g x + f x * dir u g x := by
  have hf' := (hf.differentiable (by simp) x).hasFDerivAt
  have hg' := (hg.differentiable (by simp) x).hasFDerivAt
  simp [dir, (hf'.mul hg').fderiv, mul_comm, add_comm]

theorem dir_dc1 (hf : ContDiff ℝ ∞ f) (J : E → E) (u v x : E) :
    dir u (dc1 J f v) x = (4 * π)⁻¹ * dir u (dir (J v) f) x := by
  have he := fderiv_const_mul ((smooth_dir hf (J v)).differentiable (by simp) x) (4 * π)⁻¹
  exact congrArg (fun L : E →L[ℝ] ℝ => L u) he

theorem Closed.conjugate_mult (h : Closed J A) (hf : ContDiff ℝ ∞ f) :
    conjugate J (mult f A) = oneTwo (dc1 J f) A := by
  funext u v w x
  have hh := h.closed (J u) (J v) (J w) x
  simp only [conjugate, mult, oneTwo, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
    dir_mul hf (h.smooth _ _), dc1]
  simp only [h.type] at hh ⊢
  linear_combination (4 * π)⁻¹ * f x * hh

theorem dir_three {G : E → E → ℝ} (hg : ∀ u, ContDiff ℝ ∞ (G u))
    (h : Closed J A) (u v a b x : E) :
    dir u (oneTwo G A v a b) x =
      (dir u (G v) x * A a b x + G v x * dir u (A a b) x) -
      (dir u (G a) x * A v b x + G a x * dir u (A v b) x) +
      (dir u (G b) x * A v a x + G b x * dir u (A v a) x) := by
  have hm (s t w : E) : DifferentiableAt ℝ (G s * A t w) x :=
    ((hg s).mul (h.smooth t w)).differentiable (by simp) x
  rw [oneTwo, ← dir_mul (hg v) (h.smooth _ _), ← dir_mul (hg a) (h.smooth _ _),
    ← dir_mul (hg b) (h.smooth _ _)]
  unfold dir
  rw [fderiv_add ((hm _ _ _).sub (hm _ _ _)) (hm _ _ _), fderiv_sub (hm _ _ _) (hm _ _ _)]
  rfl

set_option maxHeartbeats 680000 in
-- Expand the four alternating directional derivatives and cancel the four closedness sums.
theorem Closed.hessian_mult (h : Closed J A) (hf : ContDiff ℝ ∞ f) (u v a b x : E) :
    differential (conjugate J (mult f A)) u v a b x =
      twoTwo (hessian J f) A u v a b x := by
  have hg (w : E) : ContDiff ℝ ∞ (dc1 J f w) := contDiff_const.mul (smooth_dir hf _)
  rw [h.conjugate_mult hf]
  simp only [differential, Pi.sub_apply, Pi.add_apply, dir_three hg h,
    dir_dc1 hf, twoTwo, hessian]
  linear_combination -(dc1 J f u x) * h.closed v a b x + dc1 J f v x * h.closed u a b x -
    dc1 J f a x * h.closed u v b x + dc1 J f b x * h.closed u v a x

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
