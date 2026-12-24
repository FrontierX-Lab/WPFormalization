import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticRows
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticTests
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerBridge

/-! Eight short gluing equations determine the genus-four pairing with exponents seven and four. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant WP.Analysis.DifferentialPolynomials

set_option maxHeartbeats 3600000 in
-- Eliminate the short kernels from eight of the original genus-five boundary tests.
set_option maxRecDepth 8192 in
theorem seven_four (h : Quartic.FromFive) :
    defect topologicalPsiTheory 4 [7,4] = 0 := by
  let P := topologicalPsiTheory
  have a : defect P 4 [8,3] = 0 := (Tower.from_five_iff.mp h).2
  have b : defect P 4 [8,2,2] = 0 := (Tower.primitive P 4 le_rfl).symm.trans a
  obtain ⟨_,_,_,_,_,f,_,j,i,_,k,l,m,n,_,p⟩ := short_rows P h
  change defect P 4 [7,4] = 0
  linear_combination
    715 / 7 * b - 705 / 7 * a + 132 / 7 * f + 66 / 7 * j - 7272 / 35 * i +
    396 / 7 * k + 3096 / 35 * l + 1452 / 7 * m - 4176 / 5 * n - 6336 / 7 * p -
    1296427 / 1411200 * row410 P + 2519 / 3528 * row411 P -
    517 / 4410 * row420 P + 11 / 28 * row421 P + 33 / 28 * row430 P -
    29 / 2940 * row510 P + 2651 / 88200 * row511 P - 121 / 8820 * row512 P +
    187 / 4410 * row520 P + 451 / 8820 * row521 P + 143 / 735 * row530 P

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
