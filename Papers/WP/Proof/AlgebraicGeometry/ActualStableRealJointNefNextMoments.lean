import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextNumeric

/-! Exact one-point intersections with three logarithmic insertions. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External
variable (P : PsiTheory)

variable (g : ℕ)
local notation "T" => PsiTheory.psi P g [((3 * g - 2 : ℕ) : ℤ)]
local notation "A" => PsiTheory.psi P g [2, ((3 * g - 3 : ℕ) : ℤ)]
local notation "B" => PsiTheory.psi P g [3, ((3 * g - 4 : ℕ) : ℤ)]
local notation "C" => PsiTheory.psi P g [2, 2, ((3 * g - 4 : ℕ) : ℤ)]
local notation "D" => PsiTheory.psi P g [4, ((3 * g - 5 : ℕ) : ℤ)]
local notation "E" => PsiTheory.psi P g [2, 3, ((3 * g - 5 : ℕ) : ℤ)]
local notation "F" => PsiTheory.psi P g [2, 2, 2, ((3 * g - 5 : ℕ) : ℤ)]
local notation "H" => PsiTheory.psi P (g - 1) [((3 * g - 5 : ℕ) : ℤ)]
local notation "U" => PsiTheory.psi P (g - 1) [0, 2, ((3 * g - 5 : ℕ) : ℤ)]

theorem moment_one (hg : 3 ≤ g) :
    mixedJ P g (3 * g - 3) = A := by
  have hm : deficit g [3 * g - 3] = 1 := by simp [deficit,dimension]; omega
  rw [numeric P g _ (by omega) (by omega), kappaPsiSum, hm,
    show 3 * g - 2 - (3 * g - 3) = 1 by omega]
  norm_num [backgrounds_one,backgroundDegrees,Fin.prod_univ_one,pure,List.finRange_succ]
  exact P.symmetry g _ _ (List.Perm.swap _ _ [])

theorem moment_two (hg : 3 ≤ g) :
    mixedJ P g (3 * g - 4) = C - B := by
  have hm : deficit g [3 * g - 4] = 2 := by simp [deficit,dimension]; omega
  rw [numeric P g _ (by omega) (by omega), kappaPsiSum, hm,
    show 3 * g - 2 - (3 * g - 4) = 2 by omega]
  norm_num [OnePoint.backgrounds_2,backgroundDegrees,
    show (![2,0] : Fin 2 → ℕ) ≠ ![0,1] by decide,
    Finset.sum_insert, Fin.prod_univ_succ, pure, List.finRange_succ, Nat.factorial]
  let n : ℤ := ((3 * g - 4 : ℕ) : ℤ)
  have h₁ : P.psi g [n,3] = P.psi g [3,n] := P.symmetry g _ _ (List.Perm.swap _ _ [])
  have h₂ : P.psi g [n,2,2] = P.psi g [2,2,n] :=
    P.symmetry g _ _ ((List.Perm.swap _ _ [2]).trans ((List.Perm.swap _ _ []).cons 2))
  dsimp [n] at h₁ h₂
  rw [h₁,h₂]
  ring

theorem moment_three (hg : 3 ≤ g) :
    mixedJ P g (3 * g - 5) = F - 3 * E + D := by
  have hm : deficit g [3 * g - 5] = 3 := by simp [deficit,dimension]; omega
  rw [numeric P g _ (by omega) (by omega), kappaPsiSum, hm,
    show 3 * g - 2 - (3 * g - 5) = 3 by omega]
  norm_num [OnePoint.backgrounds_3,backgroundDegrees,
    show (![3,0,0] : Fin 3 → ℕ) ≠ ![1,1,0] by decide,
    show (![3,0,0] : Fin 3 → ℕ) ≠ ![0,0,1] by decide,
    show (![1,1,0] : Fin 3 → ℕ) ≠ ![0,0,1] by decide,
    Finset.sum_insert, Fin.prod_univ_succ, pure, List.finRange_succ, Nat.factorial]
  let n : ℤ := ((3 * g - 5 : ℕ) : ℤ)
  have h₁ : P.psi g [n,4] = P.psi g [4,n] := P.symmetry g _ _ (List.Perm.swap _ _ [])
  have h₂ : P.psi g [n,2,3] = P.psi g [2,3,n] :=
    P.symmetry g _ _ ((List.Perm.swap _ _ [3]).trans ((List.Perm.swap _ _ []).cons 2))
  have h₃ : P.psi g [n,2,2,2] = P.psi g [2,2,2,n] :=
    P.symmetry g _ _ ((List.Perm.swap _ _ [2,2]).trans
      (((List.Perm.swap _ _ [2]).trans ((List.Perm.swap _ _ []).cons 2)).cons 2))
  dsimp [n] at h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
