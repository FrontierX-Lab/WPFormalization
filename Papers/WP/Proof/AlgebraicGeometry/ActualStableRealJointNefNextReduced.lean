import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextLowThree
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextLowRemaining

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

theorem remaining_after_low_three :
    ∃ A : ℝ, 0 < A ∧
    ((∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g)) ↔
      Nonempty (IntersectionRealization.{0} topologicalPsiTheory) ∧
      ∀ g k : ℕ, 3 ≤ g → 4 ≤ k → k + 2 < 3 * g - 2 → (g : ℝ) < A * (k : ℝ) ^ 2 →
        mixedJ topologicalPsiTheory g (k - 1) * mixedJ topologicalPsiTheory g (k + 1) ≤
          mixedJ topologicalPsiTheory g k ^ 2) := by
  obtain ⟨A, ha, h⟩ := remaining_after_low
  refine ⟨A, ha, h.trans ?_⟩
  constructor
  · rintro ⟨R, H⟩
    exact ⟨R, fun g k hg hk => H g k hg (by omega)⟩
  rintro ⟨R, H⟩
  refine ⟨R, ?_⟩
  intro g k hg hk ht hw
  rcases eq_or_lt_of_le hk with he|he
  · subst k
    exact low_three topologicalPsiTheory hg
  exact H g k hg he ht hw

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
