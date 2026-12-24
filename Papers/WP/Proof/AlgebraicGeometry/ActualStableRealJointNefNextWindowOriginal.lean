import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextWindowMinors

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

theorem mixedJ_of_child_minors (P : PsiTheory) {g : ℕ} (hg : 4 ≤ g)
    (h : ChildMinors P g) {k : ℕ} (hk : 5 ≤ k) (ht : k < 3 * g - 2) :
    mixedJ P g (k - 1) * mixedJ P g (k + 1) ≤ mixedJ P g k ^ 2 := by
  let j := 3 * g - 2 - (k + 1)
  have he : 3 * g - 2 = k + (j + 1) := by unfold j; omega
  have hp : 0 ≤ ratioWeight (2 * ((3 * g - 2 : ℕ) : ℝ) + 1) (j + 1) := by
    rw [he]
    simp only [ratioWeight, Nat.cast_add, Nat.cast_one]
    exact mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h := window_limit 0 ⟨le_rfl, y₀_pos⟩ (d := 3 * g - 2) (n := j)
    (by omega) (by omega) (window_from_child_minors P hg h (by omega)) hp
  unfold rowWeightBase at h
  rw [rawChild_row P (g := g) (by omega) (j + 2) (by omega),
    rawChild_row P (g := g) (by omega) j (by omega),
    rawChild_row P (g := g) (by omega) (j + 1) (by omega)] at h
  rw [show 3 * g - 2 - j = k + 1 by omega,
    show 3 * g - 2 - (j + 2) = k - 1 by omega,
    show 3 * g - 2 - (j + 1) = k by omega] at h
  apply weakWindowWeight P (by omega) (by omega) ht
  rw [bracketB_eq_normalized_zero P g (k - 1) (by omega) (by omega),
    bracketB_eq_normalized_zero P g (k + 1) (by omega) (by omega),
    bracketB_eq_normalized_zero P g k (by omega) (by omega),
    show 3 * g - 2 - k = j + 1 by omega]
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg ((4 : ℝ) ^ (3 * g - 2)))
  rw [he] at h' ⊢
  simp only [ratioWeight, Nat.cast_add, Nat.cast_one] at h' ⊢
  convert h' using 1 <;> ring

theorem original_of_child_minors
    (R : Nonempty (IntersectionRealization.{0} topologicalPsiTheory))
    (h : ∀ g : ℕ, 4 ≤ g → ChildMinors topologicalPsiTheory g) :
    ∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g) := by
  obtain ⟨_, _, he⟩ := remaining_after_four
  apply he.mpr
  exact ⟨R, fun g _ hg hk ht _ =>
    mixedJ_of_child_minors topologicalPsiTheory hg (h g hg) hk (by omega)⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
