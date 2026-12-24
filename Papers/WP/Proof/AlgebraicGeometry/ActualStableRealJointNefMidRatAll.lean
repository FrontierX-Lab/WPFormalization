import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidRatRows

/-! Evaluation in natural numbers with fixed denominators. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid

open WP.External WP.Analysis.DifferentialPolynomials

theorem row20 : row 20 := by decide +kernel

theorem row21 : row 21 := by decide +kernel

theorem row22 : row 22 := by decide +kernel

theorem row23 : row 23 := by decide +kernel

theorem ok_all (g N : ℕ) (hg : 11 ≤ g) (ht : g < 24) (hn : 4 ≤ N) (hl : N ≤ 3 * g - 1) :
    ok g N := by
  refine row_ok ?_ hn hl
  interval_cases g
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid
