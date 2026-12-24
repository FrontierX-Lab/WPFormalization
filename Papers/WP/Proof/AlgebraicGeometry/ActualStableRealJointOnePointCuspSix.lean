import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointCuspFive

/-! The exact eleven signed terms for the three-cusp pairing in genus two. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint

theorem cusp_3 (ψ : List ℤ → ℝ) :
    (6 : ℕ).factorial * cuspBackground ψ 3 =
      ψ [0,0,0,2,2,2,2,2,2] - 15 * ψ [0,0,0,2,2,2,2,3] + 45 * ψ [0,0,0,2,2,3,3] -
        15 * ψ [0,0,0,3,3,3] + 20 * ψ [0,0,0,2,2,2,4] - 60 * ψ [0,0,0,2,3,4] +
        10 * ψ [0,0,0,4,4] - 15 * ψ [0,0,0,2,2,5] + 15 * ψ [0,0,0,3,5] +
        6 * ψ [0,0,0,2,6] - ψ [0,0,0,7] := by
  rw [cuspBackground, show 3 + 3 = 6 by rfl, backgrounds_6]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  norm_num [Fin.prod_univ_succ, backgroundDegrees, List.finRange_succ, Nat.factorial,
    List.replicate_succ]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint
