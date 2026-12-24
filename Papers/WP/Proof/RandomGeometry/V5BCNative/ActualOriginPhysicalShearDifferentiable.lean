import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPhysicalLambdaReadout
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Differentiable intrinsic angle and width terms for the original
logarithmic shear readout on each fixed finite contact pattern. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators

namespace WP.V5.Brownian.BC

/-- The logarithmic chord term is differentiable on the full positive
angular-gap domain, without a branch choice for the sine. -/
theorem actual_origin_log_angle_sum_differentiableOn {k : ℕ} (A : Finset (Fin k)) :
    DifferentiableOn ℝ (fun x : Fin k → ℝ => Real.log (2 * Real.sin ((∑ j ∈ A, x j) / 2)))
      {x | (∑ j ∈ A, x j) ∈ Ioo 0 (2 * Real.pi)} := by
  intro x hx
  have h : (∑ j ∈ A, x j) ∈ Ioo 0 (2 * Real.pi) := hx
  have hS : 0 < Real.sin ((∑ j ∈ A, x j) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith only [h.1]) (by linarith only [h.2])
  have hInner : DifferentiableAt ℝ (fun y : Fin k → ℝ =>
      2 * Real.sin ((∑ j ∈ A, y j) / 2)) x := by fun_prop
  exact ((Real.differentiableAt_log (mul_pos (by norm_num : 0 < (2 : ℝ)) hS).ne').comp
    x hInner).differentiableWithinAt

/-- The logarithmic horizontal separation of two true null contacts is
differentiable in the positive intervening widths. -/
theorem actual_origin_log_width_sum_differentiableOn {k : ℕ} (A : Finset (Fin k))
    (hA : A.Nonempty) :
    DifferentiableOn ℝ (fun x : Fin k → ℝ => Real.log (∑ j ∈ A, x j))
      {x | ∀ j ∈ A, 0 < x j} := by
  intro x hx
  have hS : 0 < ∑ j ∈ A, x j := Finset.sum_pos (fun j hj => hx j hj) hA
  have hInner : DifferentiableAt ℝ (fun y : Fin k → ℝ => ∑ j ∈ A, y j) x := by fun_prop
  exact ((Real.differentiableAt_log hS.ne').comp x hInner).differentiableWithinAt

end WP.V5.Brownian.BC
