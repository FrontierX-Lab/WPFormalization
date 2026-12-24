import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropRow
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropChain
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropMinor
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextWeak
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextQuadRemaining

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

open WP.External WP.Analysis.DifferentialPolynomials

theorem mixed_of_error (P : PsiTheory) {D : ℕ → ℝ} (hd : KernelBounds D)
    {g k : ℕ} (hg : 2 ≤ g) (hk : 1 ≤ k) (ht : k < 3 * g - 2)
    (he : ∀ j, 1 ≤ j → j ≤ 3 * g - 2 - k + 1 → SmallError (row P g) D (3 * g - 2) j) :
    mixedJ P g (k - 1) * mixedJ P g (k + 1) ≤ mixedJ P g k ^ 2 := by
  let m := 3 * g - 2 - k
  have hm : 1 ≤ m := by omega
  have hs := propagation hd (show m + 1 ≤ 3 * g - 2 by omega)
    (fun j _ => row_positive P hg j) ((row_grows P g).monotoneOn _) he hm (Nat.lt_succ_self m)
  have h := minor (row_positive P hg m) (row_positive P hg _) hs.2
    (slope_floor P hg hm (show k + m = 3 * g - 2 by omega))
  rw [row,row,row,
    show 3 * g - 2 - (m + 1) = k - 1 by omega,
    show 3 * g - 2 - (m - 1) = k + 1 by omega,
    show 3 * g - 2 - m = k by omega] at h
  apply weakWindowWeight P hg hk ht
  rw [bracketB_eq_normalized_zero P g (k - 1) (by omega) (by omega),
    bracketB_eq_normalized_zero P g (k + 1) (by omega) (by omega),
    bracketB_eq_normalized_zero P g k (by omega) (by omega)]
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg ((4 : ℝ) ^ (3 * g - 2)))
  unfold m at h'
  convert h' using 1 <;> ring

theorem original_of_error {D : ℕ → ℝ} (hd : KernelBounds D)
    (R : Nonempty (IntersectionRealization.{0} topologicalPsiTheory))
    (he : ∀ g : ℕ, 4 ≤ g → ∀ j, 1 ≤ j → j + 4 ≤ 3 * g - 2 →
      SmallError (row topologicalPsiTheory g) D (3 * g - 2) j) :
    ∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g) := by
  obtain ⟨_,_,h⟩ := remaining_after_top_four
  exact h.mpr ⟨R,fun g k hg hk ht _ =>
    mixed_of_error _ hd (by omega) (by omega) (by omega)
      (fun j hj ht' => he g hg j hj (by omega))⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
