import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefTopBoundary

/-! String and dilaton evaluations of the nonseparating terms at the top. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External
variable (P : PsiTheory)

theorem two_strings (g : ℕ) (hg : 1 ≤ g) (n : ℕ) :
    P.psi g [0, 0, 2, (n : ℤ)] =
      P.psi g [0, (n : ℤ)] + 2 * P.psi g [1, (n : ℤ) - 1] +
        P.psi g [2, (n : ℤ) - 2] := by
  have hn : P.psi g [-1, 2, (n : ℤ)] = 0 := by
    apply P.vanish
    exact Or.inr (Or.inl ⟨-1, by simp, by norm_num⟩)
  have h := P.string g [0, 2, (n : ℤ)] (by simp [Stable])
  have h' := P.string g [1, (n : ℤ)] (by simp [Stable]; omega)
  have h'' := P.string g [2, (n : ℤ) - 1] (by simp [Stable]; omega)
  norm_num [Finset.sum_range_succ, hn, show (n : ℤ) - 1 - 1 = (n : ℤ) - 2 by ring]
    at h h' h''
  linarith only [h, h', h'']

theorem zero_one (g : ℕ) (hg : 1 ≤ g) (n : ℕ) :
    P.psi g [1, 0, (n : ℤ)] = 2 * (g : ℝ) * P.psi g [0, (n : ℤ)] := by
  rw [P.dilaton g [0, (n : ℤ)] (by simp [Stable]; omega)]
  norm_num

theorem zero (g : ℕ) (hg : 1 ≤ g) (n : ℕ) :
    P.psi g [0, (n : ℤ)] = P.psi g [(n : ℤ) - 1] := by
  have h := P.string g [(n : ℤ)] (by simp [Stable]; omega)
  norm_num [Finset.sum_range_succ] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
