import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointCuspBackgrounds

/-! The exact seven signed terms for the two-cusp pairing in genus two. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint

def cuspBackground (ψ : List ℤ → ℝ) (n : ℕ) : ℝ :=
  ∑ l ∈ backgrounds (3 + n),
    ψ ((List.replicate n 0 ++ backgroundDegrees l).map Int.ofNat) *
      ∏ i : Fin (3 + n),
        (((-1 : ℝ) ^ (i.val + 2) / (i.val + 1).factorial) ^ (l i)) / (l i).factorial

theorem cusp_2 (ψ : List ℤ → ℝ) :
    (5 : ℕ).factorial * cuspBackground ψ 2 =
      ψ [0,0,2,2,2,2,2] - 10 * ψ [0,0,2,2,2,3] + 15 * ψ [0,0,2,3,3] +
        10 * ψ [0,0,2,2,4] - 10 * ψ [0,0,3,4] - 5 * ψ [0,0,2,5] +
        ψ [0,0,6] := by
  rw [cuspBackground, show 3 + 2 = 5 by rfl, backgrounds_5]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  norm_num [Fin.prod_univ_succ, backgroundDegrees, List.finRange_succ, Nat.factorial,
    List.replicate_succ]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint
