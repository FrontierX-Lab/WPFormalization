import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextSmallGap

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

theorem genus_three_minors (P : PsiTheory) {k : ℕ} (hk : 1 ≤ k) (ht : k < 7) :
    mixedJ P 3 (k - 1) * mixedJ P 3 (k + 1) ≤ mixedJ P 3 k ^ 2 := by
  by_cases hl : k ≤ 2
  · exact (low_strict P (by decide : 3 ≤ 3) k hk hl).le
  have hk' : 3 ≤ k := by omega
  interval_cases k
  · exact low_three P (by decide)
  · exact (genus_three_last P).le
  · exact (third_strict P 3 (by decide)).le
  change mixedJ P 3 5 * mixedJ P 3 7 ≤ mixedJ P 3 6 ^ 2
  have h₇ : mixedJ P 3 7 = P.psi 3 [7] := by
    rw [numeric P 3 7 (by decide) (by decide)]
    have hdef : deficit 3 [7] = 0 := by decide
    rw [kappaPsiSum, hdef]
    norm_num [OnePoint.backgrounds_0, pure, backgroundDegrees]
  have h₆ := moment_one P 3 (by decide)
  have h₅ := moment_two P 3 (by decide)
  norm_num at h₅ h₆
  rw [h₅, h₇, h₆]
  exact (strict_top P 3 (by decide)).le

theorem genus_three_nef {P : PsiTheory} (R : IntersectionRealization.{0} P) :
    Nonempty (OnePointNefRealization.{0} P 3) := by
  apply (OnePoint.row_iff R (by decide : 2 ≤ 3)).mpr
  intro _ k hk ht
  have hd : dimension 3 1 = 7 := by decide
  rw [hd] at ht
  rw [OnePoint.as_mixedJ R (k := k - 1) (by decide) (by omega),
    OnePoint.as_mixedJ R (k := k + 1) (by decide) (by omega),
    OnePoint.as_mixedJ R (k := k) (by decide) (by omega)]
  exact genus_three_minors P hk (by omega)

theorem remaining_after_genus_three :
    ∃ A : ℝ, 0 < A ∧
    ((∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g)) ↔
      Nonempty (IntersectionRealization.{0} topologicalPsiTheory) ∧
      ∀ g k : ℕ, 4 ≤ g → 4 ≤ k → k + 2 < 3 * g - 2 → (g : ℝ) < A * (k : ℝ) ^ 2 →
        mixedJ topologicalPsiTheory g (k - 1) * mixedJ topologicalPsiTheory g (k + 1) ≤
          mixedJ topologicalPsiTheory g k ^ 2) := by
  obtain ⟨A, ha, h⟩ := remaining_after_low_three
  refine ⟨A, ha, h.trans ?_⟩
  constructor
  · rintro ⟨R, H⟩
    exact ⟨R, fun g k hg => H g k (by omega)⟩
  rintro ⟨R, H⟩
  refine ⟨R, ?_⟩
  intro g k hg hk ht hw
  rcases eq_or_lt_of_le hg with he|he
  · subst g
    exact genus_three_minors topologicalPsiTheory (by omega) (by omega)
  exact H g k he hk ht hw

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
