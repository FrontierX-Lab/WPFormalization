import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTraceExponentialMinima
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Intrinsic real twist centers are logarithmic readouts of the genuine
positive axial trace coefficients. -/

noncomputable section
set_option autoImplicit false
open Set

namespace WP.V5.Brownian.BC

/-- A positive exponential trace with both original crossing coefficients
has its strict minimum at the explicit logarithmic physical twist. -/
theorem actual_origin_trace_centre_readout (A B C k : ℝ) (hA : 0 < A) (hB : 0 < B) (hk : 0 < k) :
    let p := Real.log (B/A) / (2*k)
    let T (t : ℝ) := A * Real.exp (k*t) + B * Real.exp (-(k*t)) + C
    ∀ t, t ≠ p → T p < T t := by
  intro p T t ht
  let R := Real.sqrt (B/A)
  have hR : 0 < R := Real.sqrt_pos.mpr (div_pos hB hA)
  have hB' : B = A * R^2 := by
    rw [show R^2 = B/A from Real.sq_sqrt (div_nonneg hB.le hA.le),mul_comm,div_mul_cancel₀ _ hA.ne']
  have hp : Real.exp (k*p) = R := by
    have hLog : 2 * Real.log R = Real.log (B/A) := calc
      _ = Real.log (R^2) := by simp
      _ = _ := congrArg Real.log (Real.sq_sqrt (div_nonneg hB.le hA.le))
    have he : k*p = Real.log R := by
      dsimp only [p]
      field_simp [hk.ne']
      linarith only [hLog]
    rw [he,Real.exp_log hR]
  let x := Real.exp (k*t)
  have hx : 0 < x := Real.exp_pos _
  have hne : x ≠ R := by
    intro he
    apply ht
    exact mul_left_cancel₀ hk.ne' (Real.exp_injective (he.trans hp.symm))
  have hDiff : T t - T p = A * (x-R)^2 / x := by
    dsimp only [T]
    rw [Real.exp_neg,Real.exp_neg,hp]
    change A*x+B*x⁻¹+C-(A*R+B*R⁻¹+C) = A*(x-R)^2/x
    rw [hB']
    field_simp [hx.ne',hR.ne']
    ring
  apply sub_pos.mp
  rw [hDiff]
  exact div_pos (mul_pos hA (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) hx

/-- The exact physical center readout is differentiable in any differentiable
positive crossing coefficients on the same finite contact pattern. -/
theorem actual_origin_trace_centre_differentiableOn {d : ℕ} {U : Set (Fin d → ℝ)}
    (A B : (Fin d → ℝ) → ℝ) (k : ℝ) (hA : DifferentiableOn ℝ A U)
    (hB : DifferentiableOn ℝ B U) (hPos : ∀ x ∈ U, 0 < A x ∧ 0 < B x) :
    DifferentiableOn ℝ (fun x => Real.log (B x / A x) / (2*k)) U := by
  intro x hx
  have h := hPos x hx
  have hInv := (differentiableAt_inv h.1.ne').comp_differentiableWithinAt x (hA x hx)
  have hInner : DifferentiableWithinAt ℝ (fun y => B y / A y) U x := by
    convert (hB x hx).mul hInv using 1
    funext y
    exact div_eq_mul_inv _ _
  have hO := Real.differentiableAt_log (div_pos h.2 h.1).ne'
  have hConstant : DifferentiableWithinAt ℝ (fun _ : Fin d → ℝ => (2*k)⁻¹) U x :=
    differentiableWithinAt_const _
  convert (hO.comp_differentiableWithinAt x hInner).mul hConstant using 1
  funext y
  exact div_eq_mul_inv _ _

end WP.V5.Brownian.BC
