import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextLow
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextRemaining

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

theorem low_strict (P : PsiTheory) {g : ℕ} (hg : 3 ≤ g)
    (k : ℕ) (hk : 1 ≤ k) (hl : k ≤ 2) :
    mixedJ P g (k - 1) * mixedJ P g (k + 1) < mixedJ P g k ^ 2 := by
  let m := 3 * g - 2 - k
  have hw : (2 * (k : ℝ) + 1) * ((m : ℝ) + 1) < (2 * (k : ℝ) + 3) * (m : ℝ) := by
    have hm : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by unfold m; omega : k + 1 ≤ m)
    linarith
  have hp : 0 < normalized P g [k] 0 :=
    normalized_pos_valid_nonempty P g _ (by simp)
      (by simp only [Stable, List.length_singleton]; omega)
      (by simp only [dimension, List.length_singleton, List.sum_singleton]; omega)
      0 ⟨le_rfl, y₀_pos.le⟩
  have hn := low_normalized P (by omega : 2 ≤ g) k hk hl
  have ht := (mul_le_mul_of_nonneg_left hn (by positivity :
    0 ≤ (2 * (k : ℝ) + 1) * ((m : ℝ) + 1))).trans_lt
      (mul_lt_mul_of_pos_right hw (sq_pos_of_pos hp))
  apply OnePoint.windowWeight P (by omega) hk (by omega)
  rw [bracketB_eq_normalized_zero P g (k - 1) (by omega) (by omega),
    bracketB_eq_normalized_zero P g (k + 1) (by omega) (by omega),
    bracketB_eq_normalized_zero P g k (by omega) (by omega)]
  have h := mul_lt_mul_of_pos_left ht (by positivity : 0 < ((4 : ℝ) ^ (3 * g - 2)) ^ 2)
  unfold m at h
  convert h using 1 <;> ring

theorem remaining_after_low :
    ∃ A : ℝ, 0 < A ∧
    ((∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g)) ↔
      Nonempty (IntersectionRealization.{0} topologicalPsiTheory) ∧
      ∀ g k : ℕ, 3 ≤ g → 3 ≤ k → k + 2 < 3 * g - 2 → (g : ℝ) < A * (k : ℝ) ^ 2 →
        mixedJ topologicalPsiTheory g (k - 1) * mixedJ topologicalPsiTheory g (k + 1) ≤
          mixedJ topologicalPsiTheory g k ^ 2) := by
  obtain ⟨A, ha, h⟩ := remaining_after_third
  refine ⟨A, ha, h.trans ?_⟩
  constructor
  · rintro ⟨R, H⟩
    exact ⟨R, fun g k hg hk => H g k hg (by omega)⟩
  rintro ⟨R, H⟩
  refine ⟨R, ?_⟩
  intro g k hg hk ht hw
  by_cases hl : k ≤ 2
  · exact (low_strict topologicalPsiTheory hg k hk hl).le
  exact H g k hg (by omega) ht hw

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
