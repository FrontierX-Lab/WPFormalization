import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextDeficitFour

/-! Fourth logarithmic moment at every genus at least four. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External
variable (P : PsiTheory)

set_option maxHeartbeats 750000 in
-- Finite DVV expansion of all allocations of the distinguished marking.
theorem two_four (g n : ℕ) (hg : 2 ≤ g) :
    15 * P.psi g [2, 4, (n : ℤ)] =
      99 * P.psi g [5, (n : ℤ)] +
      (2 * (n : ℝ) + 1) * (2 * n + 3) *
        P.psi g [4, ((n + 1 : ℕ) : ℤ)] +
      P.psi (g - 1) [0, 0, 4, (n : ℤ)] / 2 := by
  have h := P.dvv g 2 [4, (n : ℤ)] (by simp) (by simp [complexity]; omega)
  have hs : (2 : ℤ) + n - 1 = ((n + 1 : ℕ) : ℤ) := by omega
  have ht : ((2 : ℤ) + n).toNat - 1 = n + 1 := by omega
  have hp : (Finset.range 2).powerset =
      {∅, {0}, {1}, {0,1}} := by decide
  have hs₀ : P.psi g [(n : ℤ) + 1, 4] = P.psi g [4, (n : ℤ) + 1] :=
    P.symmetry _ _ _ (List.Perm.swap _ _ _)
  unfold dvvRHS at h
  generalize hG : g + 1 = G at h
  norm_num [weighted, doubleWeight, selected, Finset.sum_range_succ, show g ≠ 0 by omega,
    show oddFactorial 0 = 1 by decide, show oddFactorial 2 = 15 by decide,
      show oddFactorial 4 = 945 by decide, show oddFactorial 5 = 10395 by decide,
    hs, ht, hp, top_anchor_psi_single_zero, zero_four, hs₀,
    show List.range 2 = [0, 1] by decide, Finset.sum_add_distrib,
    show ({0} : Finset ℕ) ∉
      ({{1},{0,1}} : Finset (Finset ℕ)) by decide,
    show ({1} : Finset ℕ) ∉
      ({{0,1}} : Finset (Finset ℕ)) by decide] at h
  subst G
  have h₃ : (oddFactorial (n + 1) : ℝ) =
      oddFactorial n *
        (2 * (n : ℝ) + 3) := by
    rw [oddFactorial_succ]
    push_cast
    ring
  rw [h₃] at h
  have hn : 945 * (oddFactorial n : ℝ) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (by exact_mod_cast oddFactorial_ne_zero n)
  apply mul_left_cancel₀ hn
  push_cast
  convert h using 1 <;> ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
