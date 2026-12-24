import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextSums

/-! Exact one-point intersections with three logarithmic insertions. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External
variable (P : PsiTheory)

theorem four (g n : ℕ) (hg : 2 ≤ g) :
    945 * P.psi g [4, (n : ℤ)] =
      (2 * (n : ℝ) + 1) * (2 * n + 3) * (2 * n + 5) * (2 * n + 7) *
        P.psi g [((n + 3 : ℕ) : ℤ)] +
      15 * P.psi (g - 1) [0, 2, (n : ℤ)] +
      9 / 2 * P.psi (g - 1) [1, 1, (n : ℤ)] +
      3 / 8 * P.psi (g - 1) [1, (n : ℤ)] := by
  have h := P.dvv g 4 [(n : ℤ)] (by simp) (by simp [complexity]; omega)
  have hs : (4 : ℤ) + n - 1 = ((n + 3 : ℕ) : ℤ) := by omega
  have ht : ((4 : ℤ) + n).toNat - 1 = n + 3 := by omega
  have hp : ({0} : Finset ℕ).powerset = {∅, {0}} := by decide
  have he : P.psi (g - 1) [2, 0, (n : ℤ)] = P.psi (g - 1) [0, 2, (n : ℤ)] :=
    P.symmetry _ _ _ (List.Perm.swap _ _ _)
  unfold dvvRHS at h
  generalize hG : g + 1 = G at h
  norm_num [weighted, doubleWeight, selected, Finset.sum_range_succ, show g ≠ 0 by omega,
    show oddFactorial 0 = 1 by decide, show oddFactorial 1 = 3 by decide,
    show oddFactorial 2 = 15 by decide, show oddFactorial 4 = 945 by decide,
    hs, ht, hp, top_anchor_psi_single_zero, bare_two, he] at h
  subst G
  have h₁ := congrArg (fun r : ℝ => 3 * 3 * oddFactorial n * r)
    (only_one g (by omega) (fun i => P.psi i [1, (n : ℤ)]))
  have h₂ := congrArg (fun r : ℝ => 3 * 3 * oddFactorial n * r)
    (last_one g (by omega) (fun i => P.psi i [1, (n : ℤ)]))
  rw [Finset.mul_sum] at h₁ h₂
  simp only [← one P] at h₁ h₂
  have h₃ : (oddFactorial (n + 3) : ℝ) =
      oddFactorial n * (2 * (n : ℝ) + 3) * (2 * n + 5) * (2 * n + 7) := by
    rw [oddFactorial_succ, oddFactorial_succ, oddFactorial_succ]
    push_cast
    ring
  rw [h₃] at h
  have hn : (oddFactorial n : ℝ) ≠ 0 := by exact_mod_cast oddFactorial_ne_zero n
  apply mul_left_cancel₀ hn
  push_cast
  simp only [mul_assoc, mul_comm, mul_left_comm] at h₁ h₂ h
  rw [Finset.sum_add_distrib,h₁,h₂] at h
  convert h using 1 <;> ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
