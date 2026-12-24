import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropStep

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

variable {U : ℕ → ℝ} {m k : ℕ}

theorem minor (hu : 0 < U m) (hv : 0 < U (m - 1))
    (h : slope U (m + 1) - slope U m ≤ Real.pi ^ 2 / 15)
    (hf : Real.pi ^ 2 / 30 * (2 * (k : ℝ) + 1) ≤ slope U m) :
    (2 * (k : ℝ) + 1) * ((m : ℝ) + 1) * U (m + 1) * U (m - 1) ≤
      (2 * (k : ℝ) + 3) * m * U m ^ 2 := by
  have hs : (2 * (k : ℝ) + 1) * slope U (m + 1) ≤
      (2 * (k : ℝ) + 3) * slope U m := by
    linarith only [hf,mul_le_mul_of_nonneg_left h
      (show 0 ≤ 2 * (k : ℝ) + 1 by positivity)]
  rw [slope,slope,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hs
  field_simp at hs
  linarith only [hs]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
