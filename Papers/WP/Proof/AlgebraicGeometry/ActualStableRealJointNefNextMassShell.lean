import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextMassPair

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem rawChild_shell (P : PsiTheory) {g m t : ℕ} (hg : 2 ≤ g)
    (hd : t + 2 + m = 3 * g - 2) :
    2 * rawChild P g m = ∑ u ∈ Finset.range (t + 1), markedPair P g u (t - u) := by
  rw [rawChild, show 3 * g - 2 - m = t + 2 by omega,
    normalizedChildren_as_normInt]
  have he (u : ℕ) (hu : u ∈ Finset.range (t + 1)) :
      (((t + 2 : ℕ) : ℤ) - 2 - u) = ((t - u : ℕ) : ℤ) := by
    have := Finset.mem_range.mp hu
    omega
  simp only [List.length_nil, Finset.range_zero, Finset.sum_empty, zero_add,
    show g ≠ 0 by omega, ite_false, show t + 2 - 1 = t + 1 by omega, Finset.powerset_empty,
    Finset.sum_singleton, Finset.sdiff_empty, mul_add, ← mul_assoc]
  norm_num only [one_mul]
  unfold markedPair
  rw [Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro u hu
    rw [he u hu]
    simp [normInt]
  apply Finset.sum_congr rfl
  intro u hu
  rw [he u hu]
  simp [normInt, selected]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
