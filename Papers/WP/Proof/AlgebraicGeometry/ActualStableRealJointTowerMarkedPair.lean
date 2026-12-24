import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeQuinticDegree
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedShort

/-! Shorter gluing equations for the measured genus-five residuals. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Universal Polynomial WP.Analysis.DifferentialPolynomials

local notation "P" => topologicalPsiTheory

set_option maxHeartbeats 18000000 in
-- Combine the actual boundary discrepancies with the two characteristic identities.
set_option maxRecDepth 8192 in
theorem marked_6_5_5
    (hp : Cubic.FourFour)
    (h4 : ∀ i : ℕ, mixedGap P 4 (1 :: List.replicate i 0) ((3*4-3)+i) = 0)
    (h5 : ∀ i : ℕ, mixedGap P 5 (1 :: List.replicate i 0) ((3*5-3)+i) = 0) :
    residual [6,5,5] + 1600 / 11 * residual [11,4] - 160 / 3 * residual [10,4,2] - 70 / 3 *
      residual [10,3,3] + 40 / 3 * residual [9,4,3] + 4 * residual [7,6,3] + 16 / 3 * residual
      [7,5,4] = 0 := by
  obtain ⟨v0_0,v0_1,v0_2,_,_,_,v0_6,_,_,v0_9,v0_10,_,_,v0_13,_,_⟩ := short_residuals P
  rw [← v0_0, ← v0_13, ← v0_10, ← v0_9, ← v0_6, ← v0_2, ← v0_1]
  have hc (d : List ℤ) : defect P 3 d = 0 :=
    sub_eq_zero.mpr ((Cubic.agreement_iff_pivot P).mpr hp d)
  simp only [hc]
  linear_combination
    -30211 / 33264 * marked_eq43 h4 (-1) - 20627 / 5544 * marked_eq43 h4 0 - 5 / 12 *
      marked_eq44 h4 (-1) + 5 / 3 * marked_eq44 h4 0 - 773 / 9072 * marked_eq53 h5 (-1) - 415 /
      2268 * marked_eq53 h5 0 - 29 / 252 * marked_eq54 h5 (-1) + 11 / 21 * marked_eq54 h5 0 - 4
      / 63 * marked_eq54 h5 2 - 9858533 / 5588352 * row410 P + 742025 / 465696 * row411 P - 127
      / 216 * row412 P - 12909 / 17248 * row420 P - 43 / 216 * row421 P + 3 / 4 * row430 P -
      127817 / 997920 * row510 P + 607 / 18144 * row511 P + 311 / 1512 * row512 P - 167 / 432 *
      row520 P + 419 / 756 * row521 P + 359 / 504 * row530 P

set_option maxHeartbeats 18000000 in
-- Combine the actual boundary discrepancies with the two characteristic identities.
set_option maxRecDepth 8192 in
theorem marked_8_6_2
    (h4 : ∀ i : ℕ, mixedGap P 4 (1 :: List.replicate i 0) ((3*4-3)+i) = 0)
    (h5 : ∀ i : ℕ, mixedGap P 5 (1 :: List.replicate i 0) ((3*5-3)+i) = 0) :
    residual [8,6,2] + 6388 / 11 * residual [11,4] + 900 / 11 * residual [10,5] + 3 * residual
      [10,4,2] + 1 / 2 * residual [9,5,2] = 0 := by
  obtain ⟨_,_,_,_,_,v0_5,_,v0_7,_,_,v0_10,v0_11,_,v0_13,_,_⟩ := short_residuals P
  rw [← v0_5, ← v0_13, ← v0_11, ← v0_10, ← v0_7]
  linear_combination
    3721 / 88704 * marked_eq43 h4 (-1) + 237619 / 110880 * marked_eq43 h4 0 + 11 / 4320 *
      marked_eq44 h4 (-1) - 11 / 720 * marked_eq44 h4 0 + 11 / 2160 * marked_eq44 h4 2 - 24737
      / 362880 * marked_eq53 h5 (-1) + 63509 / 90720 * marked_eq53 h5 0 + 11 / 10080 *
      marked_eq54 h5 (-1) - 11 / 1680 * marked_eq54 h5 0 + 11 / 5040 * marked_eq54 h5 2 +
      8231831 / 16558080 * row410 P - 2156411 / 18627840 * row411 P - 167 / 8640 * row412 P +
      817079 / 846720 * row420 P - 191 / 4320 * row421 P - 43 / 576 * row430 P + 1526563 /
      39916800 * row510 P + 67819 / 725760 * row511 P - 649 / 60480 * row512 P + 823 / 2688 *
      row520 P - 577 / 30240 * row521 P - 101 / 4032 * row530 P

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
