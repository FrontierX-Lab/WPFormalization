import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropStep
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextShellMonotone

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

def row (P : PsiTheory) (g m : ℕ) := normalized P g [3 * g - 2 - m] 0

variable (P : PsiTheory) {g k m : ℕ}

theorem row_positive (hg : 2 ≤ g) (m : ℕ) : 0 < row P g m :=
  normalized_pos_valid_nonempty P g _ (by simp)
    (by simp only [Stable,List.length_singleton]; omega)
    (by simp only [dimension,List.length_singleton,List.sum_singleton]; omega)
    0 ⟨le_rfl,y₀_pos.le⟩

theorem row_grows (g : ℕ) : Monotone (row P g) := by
  apply monotone_nat_of_le_succ
  intro i
  unfold row
  by_cases hi : i < 3 * g - 2
  · exact (show normalized P g [3 * g - 2 - i] 0 ≤ _ by
      simpa only [show 3 * g - 2 - (i + 1) + 1 = 3 * g - 2 - i by omega] using
        one_mark_raise P g (3 * g - 2 - (i + 1)))
  rw [show 3 * g - 2 - (i + 1) = 3 * g - 2 - i by omega]

theorem slope_floor (hg : 2 ≤ g) (hm : 1 ≤ m) (he : k + m = 3 * g - 2) :
    Real.pi ^ 2 / 30 * (2 * (k : ℝ) + 1) ≤ slope (row P g) m := by
  have hh : (k : ℝ) + m + 2 = 3 * (g : ℝ) :=
    by exact_mod_cast (show k + m + 2 = 3 * g by omega)
  rw [slope,le_div_iff₀ (row_positive P hg _),row,row,
    show 3 * g - 2 - m = k by omega,show 3 * g - 2 - (m - 1) = k + 1 by omega]
  have h := mass_single P g k
  rw [show 3 * (g : ℝ) - 2 - k = (m : ℝ) by linarith only [hh]] at h
  rw [mul_assoc]
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
