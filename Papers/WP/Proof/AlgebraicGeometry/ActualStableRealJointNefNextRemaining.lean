import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextMoments
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextGap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointRemaining

/-! Exact one-point intersections with three logarithmic insertions. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External
variable (P : PsiTheory)

open WP.Analysis.DifferentialPolynomials

theorem third_strict (g : ℕ) (hg : 3 ≤ g) :
    mixedJ P g (3 * g - 5) * mixedJ P g (3 * g - 3) < mixedJ P g (3 * g - 4) ^ 2 := by
  rw [moment_three P g hg,moment_two P g hg,moment_one P g hg]
  exact strict_third P g hg

theorem remaining_after_third :
    ∃ A : ℝ, 0 < A ∧
    ((∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g)) ↔
      Nonempty (IntersectionRealization.{0} topologicalPsiTheory) ∧
      ∀ g k : ℕ, 3 ≤ g → 1 ≤ k → k + 2 < 3 * g - 2 → (g : ℝ) < A * (k : ℝ) ^ 2 →
        mixedJ topologicalPsiTheory g (k - 1) * mixedJ topologicalPsiTheory g (k + 1) ≤
          mixedJ topologicalPsiTheory g k ^ 2) := by
  obtain ⟨A,ha,h⟩ := OnePoint.remaining_iff
  refine ⟨A,ha,h.trans ?_⟩
  constructor
  · rintro ⟨R,H⟩
    exact ⟨R,fun g k hg hk ht => H g k hg hk (by omega)⟩
  rintro ⟨R,H⟩
  refine ⟨R,?_⟩
  intro g k hg hk ht hw
  by_cases hf : k + 2 < 3 * g - 2
  · exact H g k hg hk hf hw
  rw [show k - 1 = 3 * g - 5 by omega,show k + 1 = 3 * g - 3 by omega,
    show k = 3 * g - 4 by omega]
  exact (third_strict topologicalPsiTheory g hg).le

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
