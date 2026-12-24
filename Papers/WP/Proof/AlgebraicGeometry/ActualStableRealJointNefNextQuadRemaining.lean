import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextQuadGap

/-! Fourth logarithmic moment at every genus at least four. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External
variable (P : PsiTheory)

open WP.Analysis.DifferentialPolynomials

theorem fourth_strict (g : ℕ) (hg : 4 ≤ g) :
    mixedJ P g (3 * g - 6) * mixedJ P g (3 * g - 4) < mixedJ P g (3 * g - 5) ^ 2 := by
  have hT : 0 < PsiTheory.psi P g [((3 * g - 2 : ℕ) : ℤ)] := by
    have ht : 0 < pure P g [3 * g - 2] := by
      rw [WP.one_point P g (by omega)]
      positivity
    simpa [pure] using ht
  have hg' : 0 ≤ (g : ℝ) - 4 := sub_nonneg.mpr (by exact_mod_cast hg)
  apply sub_pos.mp
  rw [fourth_gap P g hg, fourthDiscriminant]
  positivity

theorem remaining_after_top_four :
    ∃ A : ℝ, 0 < A ∧
    ((∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g)) ↔
      Nonempty (IntersectionRealization.{0} topologicalPsiTheory) ∧
      ∀ g k : ℕ, 4 ≤ g → 5 ≤ k → k + 3 < 3 * g - 2 → (g : ℝ) < A * (k : ℝ) ^ 2 →
        mixedJ topologicalPsiTheory g (k - 1) * mixedJ topologicalPsiTheory g (k + 1) ≤
          mixedJ topologicalPsiTheory g k ^ 2) := by
  obtain ⟨A,ha,h⟩ := remaining_after_four
  refine ⟨A,ha,h.trans ?_⟩
  constructor
  · rintro ⟨R,H⟩
    exact ⟨R,fun g k hg hk ht => H g k hg hk (by omega)⟩
  rintro ⟨R,H⟩
  refine ⟨R,?_⟩
  intro g k hg hk ht hw
  by_cases hf : k + 3 < 3 * g - 2
  · exact H g k hg hk hf hw
  rw [show k - 1 = 3 * g - 6 by omega,show k + 1 = 3 * g - 4 by omega,
    show k = 3 * g - 5 by omega]
  exact (fourth_strict topologicalPsiTheory g hg).le

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
