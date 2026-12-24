import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticShortPair
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticBoth

/-! Measured geometric boundaries containing the first two of the nine outstanding rows. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal
open WP.Analysis.DifferentialPolynomials

namespace Nine

set_option maxHeartbeats 3000000 in
-- Cancel loop and separating errors simultaneously in the measured genus-four rows.
theorem boundary_655 :
    boundary geometricPsi 5 [6,5,5] + 4 * boundary geometricPsi 5 [7,6,3] + 24 * boundary
      geometricPsi 5 [9,4,3] - 12 * boundary geometricPsi 5 [9,5,2] - 9 * boundary geometricPsi 5
      [9,6] - 14 * boundary geometricPsi 5 [10,3,3] + 161 * boundary geometricPsi 5 [10,5] + 32 *
      boundary geometricPsi 5 [11,3,2] = 118949267 / 3344302080 := by
  let T := topologicalPsiTheory
  obtain ⟨b0,_,b2,_,_,_,b6,b7,b8,b9,_,b11,b12,_,_,_⟩ := Sixteen.readings T
  obtain ⟨s0,_,s2,_,_,_,s6,s7,s8,s9,_,s11,s12,_,_,_⟩ := cut_rows T
  obtain ⟨l0,_,l2,_,_,_,l6,l7,l8,l9,_,l11,l12,_,_,_⟩ := loop_rows T
  norm_num [separating,b0,b2,b6,b7,b8,b9,b11,b12,
    l0,l2,l6,l7,l8,l9,l11,l12] at s0 s2 s6 s7 s8 s9 s11 s12
  linear_combination
    s0 + 4 * s2 + 24 * s6 - 12 * s7 - 9 * s8 - 14 * s9 + 161 * s11 + 32 * s12 - 19 / 72 * row430
      T + 25 / 216 * row421 T - 7657 / 30240 * row420 T + 349 / 2240 * row411 T - 12389 / 48384 *
      row410 T - 5 / 108 * row412 T + 1 / 576 * cubic_defect T

theorem residual_655 :
    residual [6,5,5] = 12 * geometricPsi 5 [0,6,5,5] + 4 * boundary geometricPsi 5 [7,6,3] + 24 *
      boundary geometricPsi 5 [9,4,3] - 12 * boundary geometricPsi 5 [9,5,2] - 9 * boundary
      geometricPsi 5 [9,6] - 14 * boundary geometricPsi 5 [10,3,3] + 161 * boundary geometricPsi
      5 [10,5] + 32 * boundary geometricPsi 5 [11,3,2] - 118949267 / 3344302080 := by
  norm_num [residual]
  linear_combination -boundary_655

set_option maxHeartbeats 3000000 in
-- Cancel loop and separating errors simultaneously in the measured genus-four rows.
theorem boundary_862 :
    boundary geometricPsi 5 [8,6,2] - 4 * boundary geometricPsi 5 [9,5,2] + 9 * boundary
      geometricPsi 5 [10,4,2] - 16 * boundary geometricPsi 5 [11,3,2] + 25 * boundary
      geometricPsi 5 [12,2,2] = 4909 / 19906560 := by
  let T := topologicalPsiTheory
  obtain ⟨_,_,_,_,_,b5,_,b7,_,_,b10,_,b12,_,b14,_⟩ := Sixteen.readings T
  obtain ⟨_,_,_,_,_,s5,_,s7,_,_,s10,_,s12,_,s14,_⟩ := cut_rows T
  obtain ⟨_,_,_,_,_,l5,_,l7,_,_,l10,_,l12,_,l14,_⟩ := loop_rows T
  norm_num [separating,b5,b7,b10,b12,b14,
    l5,l7,l10,l12,l14] at s5 s7 s10 s12 s14
  linear_combination
    s5 - 4 * s7 + 9 * s10 - 16 * s12 + 25 * s14 + 383 / 30240 * row420 T + 383 / 60480 * row411 T
      - 919 / 34560 * row410 T

theorem residual_862 :
    residual [8,6,2] = 12 * geometricPsi 5 [0,8,6,2] - 4 * boundary geometricPsi 5 [9,5,2] + 9 *
      boundary geometricPsi 5 [10,4,2] - 16 * boundary geometricPsi 5 [11,3,2] + 25 * boundary
      geometricPsi 5 [12,2,2] - 4909 / 19906560 := by
  norm_num [residual]
  linear_combination -boundary_862

end Nine

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
