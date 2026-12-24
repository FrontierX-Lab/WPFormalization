import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextMassEdge

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem raw_mass_lower (P : PsiTheory) {g m t : ℕ} (hg : 2 ≤ g)
    (hd : t + 3 + m = 3 * g - 2) :
    Real.pi ^ 2 / 15 * (t : ℝ) * rawChild P g m ≤
      ((m : ℝ) + 1) * rawChild P g (m + 1) := by
  have h (u) (hu : u ∈ Finset.range (t + 1)) :
      Real.pi ^ 2 / 30 * ((2 * (u : ℝ) + 1) * markedPair P g (u + 1) (t - u) +
        (2 * ((t - u : ℕ) : ℝ) + 1) * markedPair P g u (t - u + 1)) ≤
      ((m : ℝ) + 1) * markedPair P g u (t - u) := by
    have hi := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
    have he : 3 * (g : ℝ) = t + m + 5 := by exact_mod_cast (by omega : 3 * g = t + m + 5)
    have he' : 3 * (g : ℝ) - 4 - (u + ((t - u : ℕ) : ℝ)) = m + 1 := by
      rw [Nat.cast_sub hi, he]
      ring
    rw [← he']
    exact mass_pair P g u (t - u) hg (by omega)
  have hr := Finset.sum_le_sum h
  rw [← Finset.mul_sum, ← Finset.mul_sum, edge_shift,
    ← rawChild_shell P hg (t := t + 1) (m := m) (by omega),
    ← rawChild_shell P hg (t := t) (m := m + 1) (by omega)] at hr
  have he := add_nonneg (markedPair_nonneg P g 0 (t + 1)) (markedPair_nonneg P g (t + 1) 0)
  linear_combination hr / 2 + Real.pi ^ 2 / 60 * he

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
