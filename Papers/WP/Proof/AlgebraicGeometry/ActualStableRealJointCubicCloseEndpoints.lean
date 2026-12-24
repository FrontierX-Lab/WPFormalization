import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseActual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstSeparated
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicGRR

/-! Unconditional checks of the original exceptional lists, using the actual WP pairing. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

/-- The degree-nine Todd expression vanishes already by the genus-three calculation. -/
theorem geometric_todd_degree_zero : toddDegree = 0 :=
  degree_iff_four_four.mpr geometric_four_four

theorem geometric_from_four_actual : FromFour :=
  Quartic.higher_iff_from_four.mp geometric_higher

theorem geometric_quartic_nine : Quartic.Nine :=
  (Quartic.from_four_iff_ten.mp geometric_from_four_actual).1

theorem geometric_from_five_actual : Quartic.FromFive :=
  (Quartic.from_four_iff_ten.mp geometric_from_four_actual).2.2

/-- All separated exponents, including the critical genus-five stratum. -/
theorem geometric_separated : Quintic.Separated :=
  geometric_from_five.mp geometric_from_five_actual

/-- The nine individual residuals of the original genus-five list. -/
theorem geometric_nine_remaining : Quintic.NineRemaining :=
  geometric_nine_of_five (geometric_separated 5 (by decide))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
