import Papers.WP.Proof.AlgebraicGeometry.ActualComplexRadialTruncation
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! The real differential of a logarithmic norm with Chern normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open ContinuousAlternatingMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E →L[ℝ] E) {f : E → ℝ} {x : E}

/-- Normalized real one-form with curvature the negative Laplacian over four pi
on a holomorphic line. -/
def dc (f : E → ℝ) (x : E) : E [⋀^Fin 1]→L[ℝ] ℝ :=
  (4 * π)⁻¹ • (ofSubsingleton ℝ E ℝ (0 : Fin 1) (fderiv ℝ f x)).compContinuousLinearMap J

theorem dc_apply (v : Fin 1 → E) : dc J f x v = (4 * π)⁻¹ * fderiv ℝ f x (J (v 0)) := rfl

theorem dc_smooth (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (dc J f) x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := h.fderiv_right (by simp)
  let T := ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  let B := compContinuousLinearMapCLM (F := ℝ) (ι := Fin 1) J
  exact (B.contDiff.contDiffAt.comp x
    (T.toLinearIsometry.toContinuousLinearMap.contDiff.contDiffAt.comp x hd)).const_smul _

theorem dc_two (h : ContDiffAt ℝ ∞ f x) (u v : E) :
    extDeriv (dc J f) x ![u, v] = (4 * π)⁻¹ *
      (fderiv ℝ (fun y => fderiv ℝ f y (J v)) x u -
        fderiv ℝ (fun y => fderiv ℝ f y (J u)) x v) := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := h.fderiv_right (by simp)
  have he (w : E) : DifferentiableAt ℝ (fun y => fderiv ℝ f y (J w)) x :=
    (hd.differentiableAt (by simp)).clm_apply (differentiableAt_const _)
  rw [extDeriv_apply ((dc_smooth J h).differentiableAt (by simp)), Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, dc_apply]
  change fderiv ℝ (fun y => (4 * π)⁻¹ * fderiv ℝ f y (J v)) x u +
    -(fderiv ℝ (fun y => (4 * π)⁻¹ * fderiv ℝ f y (J u)) x v) = _
  rw [((he v).hasFDerivAt.const_mul _).fderiv, ((he u).hasFDerivAt.const_mul _).fderiv]
  simp [mul_sub]
  ring

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
