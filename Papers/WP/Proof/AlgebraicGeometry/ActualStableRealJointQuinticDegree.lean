import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticSolve
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNineInterface

/-! Degree nine and the genus-five boundary discrepancy on the same actual atlas. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open WP.Analysis.DifferentialPolynomials

theorem weighted_degree : weightedResidual = 57480192 * Cubic.toddDegree := by
  let P := topologicalPsiTheory
  obtain ⟨_,_,_,h44,_⟩ := OnePointTop.three_primitives P
  rw [← defect_eq P,defect,h44,Cubic.todd_degree_defect]

theorem weighted_boundary :
    weightedResidual =
      36 * (10 * Quartic.residual [9,3] - 9 * Quartic.residual [9,2,2]) := by
  rw [weighted_degree,Quartic.residual_degree]
  ring

theorem weighted_iff : weightedResidual = 0 ↔ Cubic.FourFour := by
  rw [weighted_degree,mul_eq_zero,or_iff_right (by norm_num),Cubic.degree_iff_four_four]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
