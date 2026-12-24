import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextSmallTwo

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem genus_three_top (P : PsiTheory) :
    normalized P 3 [4] 0 = 47209 / 9216 * (Real.pi ^ 2 / 2) ^ 3 ∧
    normalized P 3 [5] 0 = 41591 / 3072 * (Real.pi ^ 2 / 2) ^ 2 := by
  have ht : P.psi 3 [((3 * 3 - 2 : ℕ) : ℤ)] = 1 / 82944 := by
    have h := WP.one_point P 3 (by decide)
    norm_num [pure, Nat.factorial] at h ⊢
    exact h
  have h₄ := moment_three P 3 (by decide)
  have h₅ := moment_two P 3 (by decide)
  rw [numeric P 3 _ (by decide) (by decide), tau_two_two_two P 3 (by decide),
    tau_two_three P 3 (by decide), tau_four P 3 (by decide), ht] at h₄
  rw [numeric P 3 _ (by decide) (by decide), tau_two_two P 3 (by decide),
    tau_three P 3 (by decide), ht] at h₅
  norm_num [Nat.factorial] at h₄ h₅
  rw [normalized_kappa_zero P 3 [4] (by decide) (by decide),
    normalized_kappa_zero P 3 [5] (by decide) (by decide)]
  norm_num [deficit, dimension, show oddFactorial 4 = 945 by decide,
    show oddFactorial 5 = 10395 by decide]
  constructor
  · linear_combination 945 * (Real.pi ^ 2 / 2) ^ 3 / 6 * h₄
  linear_combination 10395 * (Real.pi ^ 2 / 2) ^ 2 / 2 * h₅

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
