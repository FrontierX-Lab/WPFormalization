import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextDeficitFour

/-! Fourth logarithmic moment at every genus at least four. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External
variable (P : PsiTheory)

variable (g : ℕ)
local notation "r" => ((3 * g - 6 : ℕ) : ℤ)
local notation "T" => PsiTheory.psi P g [((3 * g - 2 : ℕ) : ℤ)]

set_option maxHeartbeats 600000 in
-- All five background multiplicities at deficit four contribute.
theorem moment_four (hg : 4 ≤ g) :
    mixedJ P g (3 * g - 6) =
      P.psi g [2, 2, 2, 2, r] - 6 * P.psi g [2, 2, 3, r] +
      3 * P.psi g [3, 3, r] + 4 * P.psi g [2, 4, r] - P.psi g [5, r] := by
  have hm : deficit g [3 * g - 6] = 4 := by simp [deficit, dimension]; omega
  rw [numeric P g _ (by omega) (by omega), kappaPsiSum, hm,
    show 3 * g - 2 - (3 * g - 6) = 4 by omega]
  norm_num [OnePoint.backgrounds_4, backgroundDegrees,
    show (![4,0,0,0] : Fin 4 → ℕ) ≠ ![2,1,0,0] by decide,
    show (![4,0,0,0] : Fin 4 → ℕ) ≠ ![0,2,0,0] by decide,
    show (![4,0,0,0] : Fin 4 → ℕ) ≠ ![1,0,1,0] by decide,
    show (![4,0,0,0] : Fin 4 → ℕ) ≠ ![0,0,0,1] by decide,
    show (![2,1,0,0] : Fin 4 → ℕ) ≠ ![0,2,0,0] by decide,
    show (![2,1,0,0] : Fin 4 → ℕ) ≠ ![1,0,1,0] by decide,
    show (![2,1,0,0] : Fin 4 → ℕ) ≠ ![0,0,0,1] by decide,
    show (![0,2,0,0] : Fin 4 → ℕ) ≠ ![1,0,1,0] by decide,
    show (![0,2,0,0] : Fin 4 → ℕ) ≠ ![0,0,0,1] by decide,
    show (![1,0,1,0] : Fin 4 → ℕ) ≠ ![0,0,0,1] by decide,
    Finset.sum_insert, Fin.prod_univ_succ, pure, List.finRange_succ, Nat.factorial]
  have h0 : P.psi g [r, 2, 2, 2, 2] = P.psi g [2, 2, 2, 2, r] :=
    P.symmetry _ _ _ (show ([r] ++ [2, 2, 2, 2]).Perm ([2, 2, 2, 2] ++ [r]) from
      List.perm_append_comm)
  have h1 : P.psi g [r, 2, 2, 3] = P.psi g [2, 2, 3, r] :=
    P.symmetry _ _ _ (show ([r] ++ [2, 2, 3]).Perm ([2, 2, 3] ++ [r]) from
      List.perm_append_comm)
  have h2 : P.psi g [r, 3, 3] = P.psi g [3, 3, r] :=
    P.symmetry _ _ _ (show ([r] ++ [3, 3]).Perm ([3, 3] ++ [r]) from
      List.perm_append_comm)
  have h3 : P.psi g [r, 2, 4] = P.psi g [2, 4, r] :=
    P.symmetry _ _ _ (show ([r] ++ [2, 4]).Perm ([2, 4] ++ [r]) from
      List.perm_append_comm)
  have h4 : P.psi g [r, 5] = P.psi g [5, r] :=
    P.symmetry _ _ _ (show ([r] ++ [5]).Perm ([5] ++ [r]) from
      List.perm_append_comm)
  rw [h0, h1, h2, h3, h4]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
