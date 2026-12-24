import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefTopBoundary

/-! The two low-pivot DVV equations for the second mixed moment. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External
variable (P : PsiTheory)

theorem three (g n : ℕ) (hg : 2 ≤ g) :
    105 * P.psi g [3, (n : ℤ)] =
      (2 * (n : ℝ) + 1) * (2 * n + 3) * (2 * n + 5) * P.psi g [((n + 2 : ℕ) : ℤ)] +
        3 * P.psi (g - 1) [1, 0, (n : ℤ)] + P.psi (g - 1) [0, (n : ℤ)] / 8 := by
  have h := P.dvv g 3 [(n : ℤ)] (by simp) (by simp [complexity]; omega)
  have hs : (3 : ℤ) + n - 1 = ((n + 2 : ℕ) : ℤ) := by omega
  have ht : ((3 : ℤ) + n).toNat - 1 = n + 2 := by omega
  have hp : ({0} : Finset ℕ).powerset = {∅, {0}} := by decide
  have he : P.psi (g - 1) [0, 1, (n : ℤ)] = P.psi (g - 1) [1, 0, (n : ℤ)] :=
    P.symmetry _ _ _ (List.Perm.swap _ _ _)
  unfold dvvRHS at h
  generalize hG : g + 1 = G at h
  norm_num [weighted, doubleWeight, selected, Finset.sum_range_succ, show g ≠ 0 by omega,
    show oddFactorial 0 = 1 by decide, show oddFactorial 1 = 3 by decide,
    show oddFactorial 3 = 105 by decide, hs, ht, hp, top_anchor_psi_single_zero, he] at h
  subst G
  have h₁ := congrArg (fun r : ℝ => 3 * oddFactorial n * r) (one_sum P g n (by omega))
  have h₂ := congrArg (fun r : ℝ => 3 * oddFactorial n * r) (one_sum_rev P g n (by omega))
  rw [Finset.mul_sum] at h₁ h₂
  simp only [← one P] at h₁ h₂
  have h₃ : (oddFactorial (n + 2) : ℝ) =
      oddFactorial n * (2 * (n : ℝ) + 3) * (2 * n + 5) := by
    rw [oddFactorial_succ, oddFactorial_succ]
    push_cast
    ring
  rw [h₃] at h
  have hn : (oddFactorial n : ℝ) ≠ 0 := by exact_mod_cast oddFactorial_ne_zero n
  apply mul_left_cancel₀ hn
  push_cast
  simp only [mul_assoc, mul_comm, mul_left_comm] at h₁ h₂ h
  rw [h₁, h₂] at h
  convert h using 1 <;> ring

theorem two_two (g n : ℕ) (hg : 2 ≤ g) :
    15 * P.psi g [2, 2, (n : ℤ)] =
      35 * P.psi g [3, (n : ℤ)] +
        (2 * (n : ℝ) + 1) * (2 * n + 3) * P.psi g [2, ((n + 1 : ℕ) : ℤ)] +
        P.psi (g - 1) [0, 0, 2, (n : ℤ)] / 2 + P.psi (g - 1) [0, (n : ℤ)] / 24 := by
  have h := P.dvv g 2 [2, (n : ℤ)] (by simp) (by simp [complexity]; omega)
  have hs : (2 : ℤ) + n - 1 = ((n + 1 : ℕ) : ℤ) := by omega
  have ht : ((2 : ℤ) + n).toNat - 1 = n + 1 := by omega
  have hp : (Finset.range 2).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  have he : P.psi g [(n : ℤ) + 1, 2] = P.psi g [2, (n : ℤ) + 1] :=
    P.symmetry _ _ _ (List.Perm.swap _ _ [])
  unfold dvvRHS at h
  generalize hG : g + 1 = G at h
  norm_num [weighted, doubleWeight, selected, Finset.sum_range_succ, show g ≠ 0 by omega,
    show oddFactorial 0 = 1 by decide, show oddFactorial 2 = 15 by decide,
    show oddFactorial 3 = 105 by decide, hs, ht, hp, top_anchor_psi_single_zero, he,
    show List.range 2 = [0, 1] by decide, Finset.sum_add_distrib,
    show ({0} : Finset ℕ) ∉ ({ {1}, {0, 1} } : Finset (Finset ℕ)) by decide,
    show ({1} : Finset ℕ) ≠ {0, 1} by decide] at h
  subst G
  have h₁ := congrArg (fun r : ℝ => 15 * oddFactorial n * r) (one_sum P g n (by omega))
  have h₂ := congrArg (fun r : ℝ => 15 * oddFactorial n * r) (one_sum_rev P g n (by omega))
  rw [Finset.mul_sum] at h₁ h₂
  simp only [← zero_two P] at h₁ h₂
  have h₃ : (oddFactorial (n + 1) : ℝ) = oddFactorial n * (2 * (n : ℝ) + 3) := by
    rw [oddFactorial_succ]
    push_cast
    ring
  rw [h₃] at h
  have hn : 15 * (oddFactorial n : ℝ) ≠ 0 :=
    mul_ne_zero (by norm_num) (by exact_mod_cast oddFactorial_ne_zero n)
  apply mul_left_cancel₀ hn
  push_cast
  simp only [mul_assoc, mul_comm, mul_left_comm] at h₁ h₂ h
  rw [h₁, h₂] at h
  convert h using 1 <;> ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
