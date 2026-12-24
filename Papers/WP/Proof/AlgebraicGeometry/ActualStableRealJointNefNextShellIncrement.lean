import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextShellFloor

/-! A constant upper bound for adjacent slope increments suffices. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem minor_of_step {x y z i t : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hi : 0 ≤ i) (ht : 0 ≤ t)
    (h₁ : 2 / 5 * x ≤ y) (h₂ : 2 / 5 * (2 * t + 5) * x ≤ 2 * (i + 1) * y)
    (hs : (i + 2) * z / y ≤ (i + 1) * y / x + 2 / 5) :
    max ((i + 1) * (2 * t + 7)) ((i + 2) * (2 * t + 5)) * z * x ≤
      (i + 1) * (2 * t + 7) * y ^ 2 := by
  rw [div_add' _ _ _ hx.ne'] at hs
  have h := (div_le_div_iff₀ hy hx).mp hs
  rcases max_choice ((i + 1) * (2 * t + 7)) ((i + 2) * (2 * t + 5)) with he | he
  · rw [he, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < i + 2)).mp
    linear_combination h + y * h₁
  rw [he]
  linear_combination (2 * t + 5) * h + y * h₂

/-- The first forward ratio of a lower-complexity row, with the factorial restored. -/
def shellSlope (P : PsiTheory) (g i : ℕ) :=
  ((i : ℝ) + 1) * rawChild P g (i + 1) / rawChild P g i

theorem child_minors_of_step (P : PsiTheory) {g : ℕ} (hg : 4 ≤ g)
    (h : ∀ i : ℕ, i + 6 ≤ 3 * g - 2 → shellSlope P g (i + 1) ≤ shellSlope P g i + 2 / 5) :
    ChildMinors P g := by
  intro i hi
  let t := 3 * g - 2 - (i + 3)
  have hd : t + 3 + i = 3 * g - 2 := by unfold t; omega
  have ht : 3 ≤ t := by omega
  obtain ⟨h₁,h₂⟩ := raw_slope_floor P hg hd ht
  have hh := h i hi
  unfold shellSlope at hh
  rw [Nat.cast_add, Nat.cast_one, add_assoc (i : ℝ), one_add_one_eq_two] at hh
  have hp := minor_of_step (rawChild_pos P (g := g) (m := i) (by omega) (by omega))
    (rawChild_pos P (g := g) (m := i + 1) (by omega) (by omega))
    (Nat.cast_nonneg i) (Nat.cast_nonneg t) h₁ h₂ hh
  have he : ((3 * g - 2 : ℕ) : ℝ) = t + 3 + i := by exact_mod_cast hd.symm
  simp only [ratioWeight, rowWeightBase, he, Nat.cast_add, Nat.cast_one,
    show (2 : ℝ) * (t + 3 + i) + 1 - 2 * i = 2 * t + 7 by ring,
    show (2 : ℝ) * (t + 3 + i) + 1 - 2 * (i + 1) = 2 * t + 5 by ring,
    show (i : ℝ) + 1 + 1 = i + 2 by ring]
  exact hp

open WP.External WP.Analysis.DifferentialPolynomials

theorem original_of_shell_increment
    (R : Nonempty (IntersectionRealization.{0} topologicalPsiTheory))
    (h : ∀ g : ℕ, 4 ≤ g → ∀ i : ℕ, i + 6 ≤ 3 * g - 2 →
      shellSlope topologicalPsiTheory g (i + 1) ≤ shellSlope topologicalPsiTheory g i + 2 / 5) :
    ∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g) := by
  exact original_of_child_minors R fun g hg =>
    child_minors_of_step topologicalPsiTheory hg (h g hg)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
