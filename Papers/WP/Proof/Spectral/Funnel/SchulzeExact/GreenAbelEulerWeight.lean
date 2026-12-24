import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Conversion from the physical Green orbital coefficient to the
genuine Euler logarithmic derivative of the same repetition. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.SchulzeExact

/-- The original Green orbital multiplier gives precisely the standard
Euler summand with the actual primitive length and positive repetition. -/
theorem green_abel_orbital_euler_weight (s L v : ℝ) (hs : 1 < s) (hv : 0 < v) :
    (2*s-1) * (L * Real.exp (-(s-1/2)*v) / ((2*s-1) * (2 * Real.sinh (v/2)))) =
      L * Real.exp (-s*v) / (1 - Real.exp (-v)) := by
  have hS : 0 < 2*s-1 := by linarith
  have hD : 0 < 1 - Real.exp (-v) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hv))
  have hHalf : 0 < Real.exp (v/2) := Real.exp_pos _
  have hSin : 2 * Real.sinh (v/2) = Real.exp (v/2) * (1 - Real.exp (-v)) := by
    rw [Real.sinh_eq,mul_sub,mul_one,← Real.exp_add]
    have hE : v/2 + -v = -(v/2) := by ring
    rw [hE]
    ring
  have hE : Real.exp (-(s-1/2)*v) = Real.exp (v/2) * Real.exp (-s*v) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hSin,hE]
  field_simp [hS.ne',hD.ne',hHalf.ne']

end WP.V5.Spectral.SchulzeExact
