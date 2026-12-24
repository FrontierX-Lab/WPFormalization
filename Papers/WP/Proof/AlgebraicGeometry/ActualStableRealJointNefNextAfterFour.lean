import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextLowFour

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

theorem remaining_after_four :
    ∃ A : ℝ, 0 < A ∧
    ((∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g)) ↔
      Nonempty (IntersectionRealization.{0} topologicalPsiTheory) ∧
      ∀ g k : ℕ, 4 ≤ g → 5 ≤ k → k + 2 < 3 * g - 2 → (g : ℝ) < A * (k : ℝ) ^ 2 →
        mixedJ topologicalPsiTheory g (k - 1) * mixedJ topologicalPsiTheory g (k + 1) ≤
          mixedJ topologicalPsiTheory g k ^ 2) := by
  obtain ⟨A, ha, h⟩ := remaining_after_genus_three
  refine ⟨A, ha, h.trans ?_⟩
  constructor
  · rintro ⟨R, H⟩
    exact ⟨R, fun g k hg hk => H g k hg (by omega)⟩
  rintro ⟨R, H⟩
  refine ⟨R, ?_⟩
  intro g k hg hk ht hw
  rcases eq_or_lt_of_le hk with he|he
  · subst k
    exact (low_four topologicalPsiTheory (by omega : 3 ≤ g)).le
  exact H g k hg he ht hw

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
