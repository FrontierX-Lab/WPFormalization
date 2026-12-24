import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticBridge
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticLongRows
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticFourthCut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticExtra

/-! One additional genus-five test recovers the next genus-four three-point pairing. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open WP.Analysis.DifferentialPolynomials

theorem fourth_row (P : PsiTheory) (h : Quartic.FromFive) :
    13 * (defect P 5 [10,2,2,2] + 33 * defect P 5 [11,2,2]) -
      (defect P 4 [7,2,2,2] + 126 * defect P 4 [8,2,2] +
        3546 * defect P 4 [9,2] + 19494 * defect P 4 [10]) / 12 = 0 := by
  rw [← extra_upper P,← extra_loop P]
  exact extra_test P h

set_option maxHeartbeats 4500000 in
-- The quartic coefficient rows cancel both genera of the four-point contribution.
set_option maxRecDepth 8192 in
theorem seven_three_two (h : Quartic.FromFive) :
    defect topologicalPsiTheory 4 [7,3,2] = 0 := by
  let P := topologicalPsiTheory
  have a : defect P 4 [8,3] = 0 := (Tower.from_five_iff.mp h).2
  have b : defect P 4 [8,2,2] = 0 := (Tower.primitive P 4 le_rfl).symm.trans a
  have c : defect P 4 [7,4] = 0 := seven_four h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,m,n,_,p⟩ := short_rows P h
  change defect P 4 [7,3,2] = 0
  linear_combination
    -(1 / 5) * row421 P + 4 / 5 * row440 P - 5614 / 11 * a + 8 / 11 * c +
    3 / 5 * row431 P - 3 / 5 * row430 P + 21401 / 9240 * row411 P +
    21709 / 4620 * row420 P + 48 * fourth_row P h + 13 / 70 * row522 P +
    39 / 140 * row531 P + 13 / 35 * row540 P - 13 / 21 * row530 P -
    403 / 1260 * row521 P + 949 / 7560 * row520 P - 143 / 15120 * row511 P +
    1469 / 46200 * row510 P + 13 / 140 * row513 P - 143 / 1260 * row512 P -
    6240 / 11 * p - 417097 / 221760 * row410 P + 624 / 11 * n - 156 * m +
    464 * b + 1 / 5 * row413 P + 2 / 5 * row422 P

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
