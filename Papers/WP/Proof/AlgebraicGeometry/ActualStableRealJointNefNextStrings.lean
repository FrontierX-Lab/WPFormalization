import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextSums

/-! Exact one-point intersections with three logarithmic insertions. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External
variable (P : PsiTheory)

theorem single_two {g : ℕ} (hg : 1 ≤ g) (n : ℤ) :
    P.psi g [0, 2, n] = P.psi g [1, n] + P.psi g [2, n-1] := by
  have h := P.string g [2, n] (by simp [Stable]; omega)
  norm_num [Finset.sum_range_succ] at h
  exact h

theorem double_three {g : ℕ} (hg : 1 ≤ g) (n : ℤ) :
    P.psi g [0, 0, 3, n] =
      P.psi g [1, n] + 2 * P.psi g [2, n-1] + P.psi g [3, n-2] := by
  have hn : P.psi g [-1, 3, n] = 0 := by
    apply P.vanish
    exact Or.inr (Or.inl ⟨-1, by simp, by norm_num⟩)
  have h := P.string g [0, 3, n] (by simp [Stable])
  have h' := P.string g [3, n-1] (by simp [Stable]; omega)
  norm_num [Finset.sum_range_succ, hn, show n - 1 - 1 = n - 2 by ring] at h h'
  linarith only [h, h', single_two P hg n]

theorem double_two_two {g : ℕ} (n : ℤ) :
    P.psi g [0, 0, 2, 2, n] =
      2 * P.psi g [0, 2, n] + 2 * P.psi g [1, 1, n] + 4 * P.psi g [1, 2, n-1] +
        P.psi g [2, 2, n-2] := by
  have hn : P.psi g [-1, 2, 2, n] = 0 := by
    apply P.vanish
    exact Or.inr (Or.inl ⟨-1, by simp, by norm_num⟩)
  have h := P.string g [0, 2, 2, n] (by simp [Stable])
  have h' := P.string g [1, 2, n] (by simp [Stable])
  have h'' := P.string g [2, 2, n-1] (by simp [Stable])
  have he : P.psi g [0, 2, 1, n] = P.psi g [0, 1, 2, n] :=
    P.symmetry g _ _ ((List.Perm.swap _ _ _).cons 0)
  have ht : P.psi g [2, 1, n-1] = P.psi g [1, 2, n-1] :=
    P.symmetry g _ _ (List.Perm.swap _ _ _)
  norm_num [Finset.sum_range_succ, hn, show n - 1 - 1 = n - 2 by ring] at h h' h''
  linarith only [h,h',h'',he,ht]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
