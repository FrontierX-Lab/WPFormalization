import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Conjugation on the actual real matrix tangents and its trace
adjoint give the two infinitesimal annihilator tests for a handle. -/

noncomputable section

namespace WP.V5.GenuineChildCut

open Matrix
open scoped MatrixGroups

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

/-- Real adjoint action of the actual special linear holonomy matrices. -/
def actualMarkedSL2Adjoint (A : SL(2, ℝ)) (X : M₂) : M₂ :=
  (A : M₂) * X * ((A⁻¹ : SL(2, ℝ)) : M₂)

private theorem actualSL2_inv_mul_coe (A : SL(2, ℝ)) :
    ((A⁻¹ : SL(2, ℝ)) : M₂) * (A : M₂) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

theorem actualMarkedSL2Adjoint_one (X : M₂) : actualMarkedSL2Adjoint 1 X = X := by
  simp only [actualMarkedSL2Adjoint, inv_one, Matrix.SpecialLinearGroup.coe_one, one_mul, mul_one]

theorem actualMarkedSL2Adjoint_mul (A B : SL(2, ℝ)) (X : M₂) :
    actualMarkedSL2Adjoint (A * B) X =
      actualMarkedSL2Adjoint A (actualMarkedSL2Adjoint B X) := by
  simp only [actualMarkedSL2Adjoint, mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_assoc]

theorem actualMarkedSL2Adjoint_neg (A : SL(2, ℝ)) (X : M₂) :
    actualMarkedSL2Adjoint A (-X) = -actualMarkedSL2Adjoint A X := by
  simp only [actualMarkedSL2Adjoint, mul_neg, neg_mul]

/-- The conjugate has the same trace, so the infinitesimal action restricts to the tangent. -/
theorem actualMarkedSL2Adjoint_trace (A : SL(2, ℝ)) (X : M₂) :
    (actualMarkedSL2Adjoint A X).trace = X.trace := by
  unfold actualMarkedSL2Adjoint
  rw [Matrix.trace_mul_cycle, actualSL2_inv_mul_coe, one_mul]

/-- The adjoint for the trace pairing is conjugation by the inverse actual generator. -/
theorem actualMarkedSL2Adjoint_trace_mul (A : SL(2, ℝ)) (X U : M₂) :
    (actualMarkedSL2Adjoint A X * U).trace =
      (X * actualMarkedSL2Adjoint A⁻¹ U).trace := by
  simp only [actualMarkedSL2Adjoint, Matrix.mul_assoc, inv_inv]
  simpa only [Matrix.mul_assoc] using
    Matrix.trace_mul_comm (A : M₂) (X * (((A⁻¹ : SL(2, ℝ)) : M₂) * U))

/-- Testing against trace-free real two-by-two matrices detects every trace-free tangent. -/
theorem actualMarkedSL2_tracefree_eq_zero_of_trace_mul (U : M₂) (hU : U.trace = 0)
    (h : ∀ X : M₂, X.trace = 0 → (X * U).trace = 0) : U = 0 := by
  have h01 : U 0 1 = 0 := by
    have e := h !![0, 0; 1, 0] (by simp only [Matrix.trace_fin_two_of, add_zero])
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at e
    change (0 * U 0 0 + 0 * U 1 0) + (1 * U 0 1 + 0 * U 1 1) = 0 at e
    simpa only [zero_mul, one_mul, add_zero, zero_add] using e
  have h10 : U 1 0 = 0 := by
    have e := h !![0, 1; 0, 0] (by simp only [Matrix.trace_fin_two_of, add_zero])
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at e
    change (0 * U 0 0 + 1 * U 1 0) + (0 * U 0 1 + 0 * U 1 1) = 0 at e
    simpa only [zero_mul, one_mul, add_zero, zero_add] using e
  have hDiag : U 0 0 = U 1 1 := by
    have e := h !![1, 0; 0, -1] (by simp only [Matrix.trace_fin_two_of, add_neg_cancel])
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at e
    change (1 * U 0 0 + 0 * U 1 0) + (0 * U 0 1 + (-1) * U 1 1) = 0 at e
    simp only [one_mul, zero_mul, add_zero, zero_add, neg_mul] at e
    linarith only [e]
  rw [Matrix.trace_fin_two] at hU
  have h00 : U 0 0 = 0 := by linarith only [hDiag, hU]
  have h11 : U 1 1 = 0 := hDiag.symm.trans h00
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- An annihilator of the first handle-coordinate derivative is fixed by
the actual conjugate of the second generator. -/
theorem actualMarkedSL2Adjoint_fixed_of_traceSub (P : SL(2, ℝ)) (U : M₂)
    (h : ∀ X : M₂, X.trace = 0 → ((X - actualMarkedSL2Adjoint P X) * U).trace = 0) :
    actualMarkedSL2Adjoint P U = U := by
  have hZero : U - actualMarkedSL2Adjoint P⁻¹ U = 0 := by
    apply actualMarkedSL2_tracefree_eq_zero_of_trace_mul
    · rw [Matrix.trace_sub, actualMarkedSL2Adjoint_trace, sub_self]
    · intro X hX
      rw [mul_sub, Matrix.trace_sub, ← actualMarkedSL2Adjoint_trace_mul,
        ← Matrix.trace_sub, ← sub_mul]
      exact h X hX
  have hFixed := congrArg (actualMarkedSL2Adjoint P) (sub_eq_zero.mp hZero)
  rwa [← actualMarkedSL2Adjoint_mul, mul_inv_cancel, actualMarkedSL2Adjoint_one] at hFixed

/-- An annihilator of the second handle-coordinate derivative makes the two
inverse adjoint transports of the same tangent agree. -/
theorem actualMarkedSL2Adjoint_inv_eq_of_traceSub (A C : SL(2, ℝ)) (U : M₂)
    (h : ∀ Y : M₂, Y.trace = 0 →
      ((actualMarkedSL2Adjoint A Y - actualMarkedSL2Adjoint C Y) * U).trace = 0) :
    actualMarkedSL2Adjoint A⁻¹ U = actualMarkedSL2Adjoint C⁻¹ U := by
  apply sub_eq_zero.mp
  apply actualMarkedSL2_tracefree_eq_zero_of_trace_mul
  · rw [Matrix.trace_sub, actualMarkedSL2Adjoint_trace, actualMarkedSL2Adjoint_trace, sub_self]
  · intro Y hY
    rw [mul_sub, Matrix.trace_sub, ← actualMarkedSL2Adjoint_trace_mul,
      ← actualMarkedSL2Adjoint_trace_mul, ← Matrix.trace_sub, ← sub_mul]
    exact h Y hY

end WP.V5.GenuineChildCut
