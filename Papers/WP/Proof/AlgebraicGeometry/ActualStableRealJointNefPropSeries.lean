import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropStep

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

variable {U D : ℕ → ℝ} {m : ℕ}

theorem first_shift (hm : 1 ≤ m) (hp : 0 < U (m - 1)) (hp' : 0 < U m) :
    shift U (m + 1) 1 - shift U m 1 = 1 := by
  simp only [shift,Nat.add_sub_cancel,mul_div_cancel_right₀ _ hp.ne',
    mul_div_cancel_right₀ _ hp'.ne',Nat.cast_sub hm,Nat.cast_one]
  ring

theorem step_series (hm : 1 ≤ m) :
    series U D (m + 1) - series U D m =
      ∑ j ∈ Finset.range m, D (j + 1) * (shift U (m + 1) (j + 1) - shift U m (j + 1)) := by
  have he : series U D m = ∑ j ∈ Finset.range m, D (j + 1) * shift U m (j + 1) := by
    conv_rhs => arg 1; rw [← Nat.sub_add_cancel hm]
    rw [Finset.sum_range_succ,Nat.sub_add_cancel hm]
    simp [series,shift]
  rw [he,series,Nat.add_sub_cancel,← Finset.sum_sub_distrib]
  simp only [mul_sub]

theorem upper_series (h : ∀ j, 0 ≤ D j) (hm : 1 ≤ m)
    (hs : ∀ j, 1 ≤ j → j ≤ m → shift U (m + 1) j - shift U m j ≤ j) :
    series U D (m + 1) - series U D m ≤
      ∑ j ∈ Finset.range (m + 1), (j : ℝ) * D j := by
  rw [step_series hm,Finset.sum_range_succ',Nat.cast_zero,zero_mul,add_zero]
  apply Finset.sum_le_sum
  intro j hj
  rw [mul_comm _ (D _)]
  exact mul_le_mul_of_nonneg_left (hs _ (by omega) (Finset.mem_range.mp hj)) (h _)

theorem lower_series (h : ∀ j, 0 ≤ D j) (hm : 1 ≤ m)
    (hp : 0 < U (m - 1)) (hp' : 0 < U m)
    (hs : ∀ j, 1 ≤ j → j ≤ m → 0 ≤ shift U (m + 1) j - shift U m j) :
    D 1 ≤ series U D (m + 1) - series U D m := by
  rw [step_series hm]
  have hu := Finset.single_le_sum (s := Finset.range m)
    (f := fun j => D (j + 1) * (shift U (m + 1) (j + 1) - shift U m (j + 1)))
    (fun j hj => mul_nonneg (h _) (hs _ (by omega) (Finset.mem_range.mp hj)))
    (Finset.mem_range.mpr (show 0 < m from hm))
  simpa only [zero_add,first_shift hm hp hp',mul_one] using hu

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
