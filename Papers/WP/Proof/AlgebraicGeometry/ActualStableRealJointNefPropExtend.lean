import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropInduction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVEndpoint

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

variable (P : PsiTheory) {g : ℕ}

theorem extend_one (hg : 2 ≤ g) (h : Valid P g) : Box P g 1 (-0.10) (1 / 3) := by
  intro i v hi hv ht
  have hw := W_nonneg P hg (k := i + v - 1) (by omega)
  rcases eq_or_lt_of_le hi with rfl|hs
  · rw [projected_G_one P (by omega)]
    constructor <;> linarith
  obtain ⟨hl,hu⟩ := h i v (by omega) hv ht
  have he : upper g ≤ 1 / 3 := by unfold upper; split <;> norm_num
  exact ⟨hl,hu.trans (mul_le_mul_of_nonneg_right he hw)⟩

theorem extend_zero (hg : 2 ≤ g) (h : Valid P g) : Box P g 0 (-0.10) 1 := by
  intro i v _ hv ht
  have hw := W_nonneg P hg (k := i + v - 1) (by omega)
  cases i with
  | zero =>
    rw [projected_G_zero P (by omega) (by omega),zero_add,one_mul]
    rw [zero_add] at hw
    exact ⟨by linarith,le_rfl⟩
  | succ i =>
    obtain ⟨hl,hu⟩ := extend_one P hg h (i + 1) v (by omega) hv ht
    exact ⟨hl,hu.trans (mul_le_mul_of_nonneg_right (by norm_num) hw)⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
