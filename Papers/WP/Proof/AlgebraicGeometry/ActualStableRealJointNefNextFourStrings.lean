import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextDeficitFour

/-! Fourth logarithmic moment at every genus at least four. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External
variable (P : PsiTheory)

theorem single_three {g : ℕ} (hg : 1 ≤ g) (n : ℤ) :
    P.psi g [0, 3, n] = P.psi g [2, n] + P.psi g [3, n - 1] := by
  have h := P.string g [3, n] (by simp [Stable]; omega)
  norm_num [Finset.sum_range_succ] at h
  exact h

theorem single_two_two (g : ℕ) (n : ℤ) :
    P.psi g [0, 2, 2, n] = 2 * P.psi g [1, 2, n] + P.psi g [2, 2, n - 1] := by
  have h := P.string g [2, 2, n] (by simp [Stable])
  have he : P.psi g [2, 1, n] = P.psi g [1, 2, n] :=
    P.symmetry _ _ _ (List.Perm.swap _ _ _)
  norm_num [Finset.sum_range_succ, he] at h
  linarith

theorem double_four {g : ℕ} (hg : 1 ≤ g) (n : ℤ) :
    P.psi g [0, 0, 4, n] =
      P.psi g [2, n] + 2 * P.psi g [3, n - 1] + P.psi g [4, n - 2] := by
  have hn : P.psi g [-1, 4, n] = 0 := by
    apply P.vanish
    exact Or.inr (Or.inl ⟨-1, by simp, by norm_num⟩)
  have h := P.string g [0, 4, n] (by simp [Stable])
  have h' := P.string g [4, n - 1] (by simp [Stable]; omega)
  norm_num [Finset.sum_range_succ, hn, show n - 1 - 1 = n - 2 by ring] at h h'
  linarith only [h, h', single_three P hg n]

theorem double_two_three (g : ℕ) (n : ℤ) :
    P.psi g [0, 0, 2, 3, n] = P.psi g [0, 3, n] + 3 * P.psi g [1, 2, n] +
      2 * P.psi g [1, 3, n - 1] + 2 * P.psi g [2, 2, n - 1] + P.psi g [2, 3, n - 2] := by
  have hn : P.psi g [-1, 2, 3, n] = 0 := by
    apply P.vanish
    exact Or.inr (Or.inl ⟨-1, by simp, by norm_num⟩)
  have h := P.string g [0, 2, 3, n] (by simp [Stable])
  have h' := P.string g [1, 3, n] (by simp [Stable])
  have h'' := P.string g [2, 3, n - 1] (by simp [Stable])
  norm_num [Finset.sum_range_succ, hn, show n - 1 - 1 = n - 2 by ring] at h h' h''
  linarith only [h, h', h'', single_two_two P g n]

theorem double_three_twos (g : ℕ) (n : ℤ) :
    P.psi g [0, 0, 2, 2, 2, n] = 3 * P.psi g [0, 2, 2, n] + 6 * P.psi g [1, 1, 2, n] +
      6 * P.psi g [1, 2, 2, n - 1] + P.psi g [2, 2, 2, n - 2] := by
  have hn : P.psi g [-1, 2, 2, 2, n] = 0 := by
    apply P.vanish
    exact Or.inr (Or.inl ⟨-1, by simp, by norm_num⟩)
  have he (k : ℤ) : P.psi g [2, 1, 2, k] = P.psi g [1, 2, 2, k] :=
    P.symmetry _ _ _ (List.Perm.swap _ _ _)
  have he' (k : ℤ) : P.psi g [2, 2, 1, k] = P.psi g [2, 1, 2, k] :=
    P.symmetry _ _ _ ((List.Perm.swap _ _ _).cons 2)
  have ha : P.psi g [0, 2, 1, 2, n] = P.psi g [0, 1, 2, 2, n] :=
    P.symmetry _ _ _ ((List.Perm.swap _ _ _).cons 0)
  have ha' : P.psi g [0, 2, 2, 1, n] = P.psi g [0, 2, 1, 2, n] :=
    P.symmetry _ _ _ (((List.Perm.swap _ _ _).cons 2).cons 0)
  have hb : P.psi g [1, 2, 1, n] = P.psi g [1, 1, 2, n] :=
    P.symmetry _ _ _ ((List.Perm.swap _ _ _).cons 1)
  have h := P.string g [0, 2, 2, 2, n] (by simp [Stable])
  have h' := P.string g [1, 2, 2, n] (by simp [Stable])
  have h'' := P.string g [2, 2, 2, n - 1] (by simp [Stable])
  norm_num [Finset.sum_range_succ, hn, he, he', ha, ha', hb,
    show n - 1 - 1 = n - 2 by ring] at h h' h''
  linarith only [h, h', h'']

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
