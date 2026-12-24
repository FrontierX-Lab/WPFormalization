import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextDeficitFour

/-! Fourth logarithmic moment at every genus at least four. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External
variable (P : PsiTheory)

set_option maxHeartbeats 1800000 in
-- Finite DVV expansion of all allocations of the distinguished marking.
theorem four_twos (g n : ℕ) (hg : 2 ≤ g) :
    15 * P.psi g [2, 2, 2, 2, (n : ℤ)] =
      105 * P.psi g [2, 2, 3, (n : ℤ)] +
      (2 * (n : ℝ) + 1) * (2 * n + 3) *
        P.psi g [2, 2, 2, ((n + 1 : ℕ) : ℤ)] +
      P.psi (g - 1) [0, 0, 2, 2, 2, (n : ℤ)] / 2 +
      P.psi (g - 1) [0, 2, 2, (n : ℤ)] / 8 := by
  have h := P.dvv g 2 [2, 2, 2, (n : ℤ)] (by simp) (by simp [complexity])
  have hs : (2 : ℤ) + n - 1 = ((n + 1 : ℕ) : ℤ) := by omega
  have ht : ((2 : ℤ) + n).toNat - 1 = n + 1 := by omega
  have hp : (Finset.range 4).powerset =
      {∅, {0}, {1}, {2}, {3}, {0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}, {0,1,2}, {0,1,3},
      {0,2,3}, {1,2,3}, {0,1,2,3}} := by decide
  have hs₀ : P.psi g [(n : ℤ) + 1, 2, 2, 2] = P.psi g [2, 2, 2, (n : ℤ) + 1] :=
    P.symmetry _ _ _ ((List.Perm.swap _ _ _).trans
      (((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons 2)).cons 2))
  have hs₁ : P.psi g [3, 2, 2, (n : ℤ)] = P.psi g [2, 2, 3, (n : ℤ)] :=
    P.symmetry _ _ _ ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons 2))
  unfold dvvRHS at h
  generalize hG : g + 1 = G at h
  norm_num [weighted, doubleWeight, selected, Finset.sum_range_succ, show g ≠ 0 by omega,
    show oddFactorial 0 = 1 by decide, show oddFactorial 2 = 15 by decide,
      show oddFactorial 3 = 105 by decide,
    hs, ht, hp, top_anchor_psi_single_zero, zero_two_two, zero_two_two_two, hs₀, hs₁,
    show List.range 4 = [0, 1, 2, 3] by decide, Finset.sum_add_distrib,
    Finset.sum_insert, show (∅ : Finset ℕ) ∉
      ({{0},{1},{2},{3},{0,1},{0,2},{0,3},{1,2},{1,3},{2,3},
        {0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1,2,3}} : Finset (Finset ℕ)) by decide,
    show ({0} : Finset ℕ) ∉
      ({{1},{2},{3},{0,1},{0,2},{0,3},{1,2},{1,3},{2,3},
        {0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1,2,3}} : Finset (Finset ℕ)) by decide,
    show ({1} : Finset ℕ) ∉
      ({{2},{3},{0,1},{0,2},{0,3},{1,2},{1,3},{2,3},
        {0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1,2,3}} : Finset (Finset ℕ)) by decide,
    show ({2} : Finset ℕ) ∉
      ({{3},{0,1},{0,2},{0,3},{1,2},{1,3},{2,3},
        {0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1,2,3}} : Finset (Finset ℕ)) by decide,
    show ({3} : Finset ℕ) ∉
      ({{0,1},{0,2},{0,3},{1,2},{1,3},{2,3},
        {0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1,2,3}} : Finset (Finset ℕ)) by decide,
    show ({0,1} : Finset ℕ) ∉
      ({{0,2},{0,3},{1,2},{1,3},{2,3},
        {0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1,2,3}} : Finset (Finset ℕ)) by decide,
    show ({0,2} : Finset ℕ) ∉
      ({{0,3},{1,2},{1,3},{2,3},
        {0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1,2,3}} : Finset (Finset ℕ)) by decide,
    show ({0,3} : Finset ℕ) ∉
      ({{1,2},{1,3},{2,3},
        {0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1,2,3}} : Finset (Finset ℕ)) by decide,
    show ({1,2} : Finset ℕ) ∉
      ({{1,3},{2,3},
        {0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1,2,3}} : Finset (Finset ℕ)) by decide,
    show ({1,3} : Finset ℕ) ∉
      ({{2,3},
        {0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1,2,3}} : Finset (Finset ℕ)) by decide,
    show ({2,3} : Finset ℕ) ∉
      ({{0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1,2,3}} : Finset (Finset ℕ)) by decide,
    show ({0,1,2} : Finset ℕ) ∉
      ({{0,1,3},{0,2,3},{1,2,3},{0,1,2,3}} : Finset (Finset ℕ)) by decide,
    show ({0,1,3} : Finset ℕ) ∉
      ({{0,2,3},{1,2,3},{0,1,2,3}} : Finset (Finset ℕ)) by decide,
    show ({0,2,3} : Finset ℕ) ∉
      ({{1,2,3},{0,1,2,3}} : Finset (Finset ℕ)) by decide,
    show ({1,2,3} : Finset ℕ) ∉
      ({{0,1,2,3}} : Finset (Finset ℕ)) by decide] at h
  subst G
  have h₁ := congrArg (fun r : ℝ => 15 * 15 * 15 * oddFactorial n * r)
    (only_one g (by omega) (fun i => P.psi i [0, 2, 2, (n : ℤ)]))
  have h₂ := congrArg (fun r : ℝ => 15 * 15 * 15 * oddFactorial n * r)
    (last_one g (by omega) (fun i => P.psi i [0, 2, 2, (n : ℤ)]))
  rw [Finset.mul_sum] at h₁ h₂
  simp only [← zero_two P] at h₁ h₂
  have h₃ : (oddFactorial (n + 1) : ℝ) =
      oddFactorial n *
        (2 * (n : ℝ) + 3) := by
    rw [oddFactorial_succ]
    push_cast
    ring
  rw [h₃] at h
  have hn : 3375 * (oddFactorial n : ℝ) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (by exact_mod_cast oddFactorial_ne_zero n)
  apply mul_left_cancel₀ hn
  push_cast
  simp only [mul_assoc, mul_comm, mul_left_comm] at h₁ h₂ h
  rw [h₁, h₂] at h
  convert h using 1 <;> ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
