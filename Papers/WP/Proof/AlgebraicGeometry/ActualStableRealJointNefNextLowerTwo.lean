import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextEdgeTwo

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem raw_two_lower (P : PsiTheory) {g m t : ℕ} (hg : 2 ≤ g)
    (hd : t + 3 + (m + 1) = 3 * g - 2) :
    13 / 20 * (t : ℝ) * rawChild P g (m + 1) +
    3 / 5 * ((t : ℝ) - 1) * rawChild P g m ≤
      ((m : ℝ) + 2) * rawChild P g (m + 2) := by
  have h (u) (hu : u ∈ Finset.range (t + 1)) :
      13 / 40 * ((2 * (u : ℝ) + 1) * markedPair P g (u + 1) (t - u) +
        (2 * ((t - u : ℕ) : ℝ) + 1) * markedPair P g u (t - u + 1)) +
      3 / 10 * ((2 * (u : ℝ) + 1) * markedPair P g (u + 2) (t - u) +
        (2 * ((t - u : ℕ) : ℝ) + 1) * markedPair P g u (t - u + 2)) ≤
      ((m : ℝ) + 2) * markedPair P g u (t - u) := by
    have hi := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
    have he : 3 * (g : ℝ) = t + m + 6 := by exact_mod_cast (by omega : 3 * g = t + m + 6)
    have he' : 3 * (g : ℝ) - 4 - (u + ((t - u : ℕ) : ℝ)) = m + 2 := by
      rw [Nat.cast_sub hi, he]
      ring
    rw [← he']
    exact mass_pair_two P g u (t - u) hg (by omega)
  have hr := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    edge_shift, edge_shift_two,
    ← rawChild_shell P hg (t := t + 1) (m := m + 1) (by omega),
    ← rawChild_shell P hg (t := t + 2) (m := m) (by omega),
    ← rawChild_shell P hg (t := t) (m := m + 2) (by omega)] at hr
  have he := add_nonneg (markedPair_nonneg P g 0 (t + 1)) (markedPair_nonneg P g (t + 1) 0)
  have he' := add_nonneg (markedPair_nonneg P g 0 (t + 2)) (markedPair_nonneg P g (t + 2) 0)
  have he'' := add_nonneg (markedPair_nonneg P g 1 (t + 1)) (markedPair_nonneg P g (t + 1) 1)
  linear_combination hr / 2 + 13 / 80 * he + 9 / 20 * he' + 3 / 20 * he''

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
