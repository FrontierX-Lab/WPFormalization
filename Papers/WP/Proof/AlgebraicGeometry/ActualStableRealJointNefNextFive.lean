import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextDeficitFour

/-! Fourth logarithmic moment at every genus at least four. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External
variable (P : PsiTheory)

set_option maxHeartbeats 750000 in
-- Finite DVV expansion of all allocations of the distinguished marking.
theorem five (g n : ℕ) (hg : 2 ≤ g) :
    10395 * P.psi g [5, (n : ℤ)] =
      (2 * (n : ℝ) + 1) * (2 * n + 3) * (2 * n + 5) * (2 * n + 7) * (2 * n + 9) *
        P.psi g [((n + 4 : ℕ) : ℤ)] +
      105 * P.psi (g - 1) [0, 3, (n : ℤ)] + 45 * P.psi (g - 1) [1, 2, (n : ℤ)] +
      15 / 8 * P.psi (g - 1) [2, (n : ℤ)] := by
  have h := P.dvv g 5 [(n : ℤ)] (by simp) (by simp [complexity]; omega)
  have hs : (5 : ℤ) + n - 1 = ((n + 4 : ℕ) : ℤ) := by omega
  have ht : ((5 : ℤ) + n).toNat - 1 = n + 4 := by omega
  have hp : ({0} : Finset ℕ).powerset =
      {∅, {0}} := by decide
  have hs₁ : P.psi (g - 1) [3, 0, (n : ℤ)] = P.psi (g - 1) [0, 3, (n : ℤ)] :=
    P.symmetry _ _ _ (List.Perm.swap _ _ _)
  have hs₂ : P.psi (g - 1) [2, 1, (n : ℤ)] = P.psi (g - 1) [1, 2, (n : ℤ)] :=
    P.symmetry _ _ _ (List.Perm.swap _ _ _)
  unfold dvvRHS at h
  generalize hG : g + 1 = G at h
  norm_num [weighted, doubleWeight, selected, Finset.sum_range_succ, show g ≠ 0 by omega,
    show oddFactorial 0 = 1 by decide, show oddFactorial 1 = 3 by decide,
      show oddFactorial 2 = 15 by decide, show oddFactorial 3 = 105 by decide,
      show oddFactorial 5 = 10395 by decide,
    hs, ht, hp, top_anchor_psi_single_zero, bare_two, bare_three, hs₁, hs₂] at h
  subst G
  have h₁ := congrArg (fun r : ℝ => 3 * 15 * oddFactorial n * r)
    (only_one g (by omega) (fun i => P.psi i [2, (n : ℤ)]))
  have h₂ := congrArg (fun r : ℝ => 3 * 15 * oddFactorial n * r)
    (last_one g (by omega) (fun i => P.psi i [2, (n : ℤ)]))
  rw [Finset.mul_sum] at h₁ h₂
  simp only [← one P] at h₁ h₂
  have h₃ : (oddFactorial (n + 4) : ℝ) =
      oddFactorial n *
        (2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 7) * (2 * (n : ℝ) + 9) := by
    rw [oddFactorial_succ, oddFactorial_succ, oddFactorial_succ, oddFactorial_succ]
    push_cast
    ring
  rw [h₃] at h
  have hn : (oddFactorial n : ℝ) ≠ 0 := by
    exact_mod_cast oddFactorial_ne_zero n
  apply mul_left_cancel₀ hn
  push_cast
  simp only [mul_assoc, mul_comm, mul_left_comm] at h₁ h₂ h
  rw [h₁, h₂] at h
  convert h using 1 <;> ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
