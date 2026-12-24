import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointCriterion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointWindowWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointBracketWindow

/-! Remove the growing initial window from the original one-point existence criterion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint

open WP.External WP.NefFoundations

open WP.Analysis.DifferentialPolynomials

theorem strict_window (P : PsiTheory) :
    ∃ A : ℝ, 0 < A ∧ ∀ g k : ℕ, 2 ≤ g → 1 ≤ k → k < 3*g-2 → A * (k : ℝ)^2 ≤ g →
      mixedJ P g (k-1)*mixedJ P g (k+1) < mixedJ P g k ^ 2 := by
  obtain ⟨A, ha, h⟩ := bracket_window P
  exact ⟨A, ha, fun g k hg hk ht hw => windowWeight P hg hk ht (h g k hg hk ht hw)⟩

theorem remaining_iff :
    ∃ A : ℝ, 0 < A ∧
    ((∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g)) ↔
      Nonempty (IntersectionRealization.{0} topologicalPsiTheory) ∧
      ∀ g k : ℕ, 3 ≤ g → 1 ≤ k → k + 1 < 3*g-2 → (g : ℝ) < A * (k : ℝ)^2 →
        mixedJ topologicalPsiTheory g (k-1) * mixedJ topologicalPsiTheory g (k+1) ≤
          mixedJ topologicalPsiTheory g k ^ 2) := by
  obtain ⟨A, ha, h⟩ := strict_window topologicalPsiTheory
  refine ⟨A, ha, ?_⟩
  rw [original_iff]
  constructor
  · rintro ⟨R, H⟩
    exact ⟨R, fun g k hg hk ht _ => H g k hg hk ht⟩
  rintro ⟨R, H⟩
  refine ⟨R, ?_⟩
  intro g k hg hk ht
  rcases lt_or_ge (g : ℝ) (A * (k : ℝ)^2) with hw|hw
  · exact H g k hg hk ht hw
  exact (h g k (by omega) hk (by omega) hw).le

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint
