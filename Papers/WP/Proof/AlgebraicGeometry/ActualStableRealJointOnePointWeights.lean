import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointSmallBackgrounds

/-! Exact signed sums with the factorial in the original mixed pairing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint

open WP.External WP.NefFoundations

def weightedBackground (ψ : List ℤ → ℝ) (r : ℕ) : ℝ :=
  ∑ l ∈ backgrounds r, ψ (((4-r) :: backgroundDegrees l).map Int.ofNat) *
    ∏ i : Fin r,
      (((-1 : ℝ) ^ (i.val + 2) / (i.val + 1).factorial) ^ (l i)) / (l i).factorial

variable (ψ : List ℤ → ℝ)

theorem weight_0 :
    (0 : ℕ).factorial * weightedBackground ψ 0 =
      ψ [4] := by
  rw [weightedBackground, backgrounds_0]
  norm_num [Finset.sum_insert, Fin.prod_univ_succ, backgroundDegrees,
    List.finRange_succ, Nat.factorial]

theorem weight_1 :
    (1 : ℕ).factorial * weightedBackground ψ 1 =
      ψ [3,2] := by
  rw [weightedBackground, backgrounds_1]
  norm_num [Finset.sum_insert, Fin.prod_univ_succ, backgroundDegrees,
    List.finRange_succ, Nat.factorial]

theorem weight_2 :
    (2 : ℕ).factorial * weightedBackground ψ 2 =
      ψ [2,2,2] - ψ [2,3] := by
  rw [weightedBackground, backgrounds_2]
  norm_num [    show (![2,0] : Fin 2 → ℕ) ≠ ![0,1] by decide,
    Finset.sum_insert, Fin.prod_univ_succ, backgroundDegrees,
    List.finRange_succ, Nat.factorial]
  ring

theorem weight_3 :
    (3 : ℕ).factorial * weightedBackground ψ 3 =
      ψ [1,2,2,2] - 3 * ψ [1,2,3] + ψ [1,4] := by
  rw [weightedBackground, backgrounds_3]
  norm_num [    show (![3,0,0] : Fin 3 → ℕ) ≠ ![1,1,0] by decide,
    show (![3,0,0] : Fin 3 → ℕ) ≠ ![0,0,1] by decide,
    show (![1,1,0] : Fin 3 → ℕ) ≠ ![0,0,1] by decide,
    Finset.sum_insert, Fin.prod_univ_succ, backgroundDegrees,
    List.finRange_succ, Nat.factorial]
  ring

theorem weight_4 :
    (4 : ℕ).factorial * weightedBackground ψ 4 =
      ψ [0,2,2,2,2] - 6 * ψ [0,2,2,3] + 3 * ψ [0,3,3] + 4 * ψ [0,2,4] - ψ [0,5] := by
  rw [weightedBackground, backgrounds_4]
  norm_num [    show (![4,0,0,0] : Fin 4 → ℕ) ≠ ![2,1,0,0] by decide,
    show (![4,0,0,0] : Fin 4 → ℕ) ≠ ![0,2,0,0] by decide,
    show (![4,0,0,0] : Fin 4 → ℕ) ≠ ![1,0,1,0] by decide,
    show (![4,0,0,0] : Fin 4 → ℕ) ≠ ![0,0,0,1] by decide,
    show (![2,1,0,0] : Fin 4 → ℕ) ≠ ![0,2,0,0] by decide,
    show (![2,1,0,0] : Fin 4 → ℕ) ≠ ![1,0,1,0] by decide,
    show (![2,1,0,0] : Fin 4 → ℕ) ≠ ![0,0,0,1] by decide,
    show (![0,2,0,0] : Fin 4 → ℕ) ≠ ![1,0,1,0] by decide,
    show (![0,2,0,0] : Fin 4 → ℕ) ≠ ![0,0,0,1] by decide,
    show (![1,0,1,0] : Fin 4 → ℕ) ≠ ![0,0,0,1] by decide,
    Finset.sum_insert, Fin.prod_univ_succ, backgroundDegrees,
    List.finRange_succ, Nat.factorial]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint
