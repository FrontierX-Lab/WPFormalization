import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstActual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedNine
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointCuspBackgrounds

/-! A single physical boundary in degree five completes the fourth genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quartic

open WP.Analysis.DifferentialPolynomials Quintic
open WP.External.TopPairing (insertionCoeff)

local notation "P" => topologicalPsiTheory

private theorem h4 (i : ℕ) : mixedGap P 4 (1 :: List.replicate i 0) ((3*4-3)+i) = 0 := by
  rw [show (3*4-3)+i = WP.dimension 4 (i+1)-1 by unfold WP.dimension; omega]
  exact Cubic.geometric_axis_gap 4 (by decide) i 1 (by unfold WP.dimension; omega)

set_option maxHeartbeats 1800000 in
-- Expand the seven backgrounds with total excess five.
private theorem axis_five :
    1 / 120 * defect P 4 [6,5] - 1 / 24 * defect P 4 [5,5,2] -
      1 / 12 * defect P 4 [5,4,3] + 1 / 12 * defect P 4 [5,4,2,2] +
      1 / 8 * defect P 4 [5,3,3,2] - 1 / 12 * defect P 4 [5,3,2,2,2] +
      1 / 120 * defect P 4 [5,2,2,2,2,2] = 0 := by
  have h : mixedGap P 4 [5] 5 = 0 := Cubic.geometric_axis_gap 4 (by decide) 0 5 (by decide)
  rw [mixedGap,OnePoint.backgrounds_5] at h
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at h
  norm_num [signed,KMZ.mass,insertionCoeff,Fin.prod_univ_succ,backgroundDegrees,
    List.finRange_succ,Nat.factorial,List.replicate_succ] at h
  rw [defect_perm P 4 [5,2,2,2,3] [5,3,2,2,2] (by decide),
    defect_perm P 4 [5,2,3,3] [5,3,3,2] (by decide),
    defect_perm P 4 [5,2,2,4] [5,4,2,2] (by decide),
    defect_perm P 4 [5,3,4] [5,4,3] (by decide),
    defect_perm P 4 [5,2,5] [5,5,2] (by decide),
    defect_perm P 4 [5,6] [6,5] (by decide)] at h
  linear_combination h

set_option maxHeartbeats 20000000 in
-- Read the nine original linear equations from the two measured characteristics.
set_option maxRecDepth 16384 in
theorem physical_system : System (signed P 4) := by
  unfold System
  rw [show signed P 4 = _ from funext (Quintic.reverse P 4)]
  norm_num [List.reverse_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination
      -1 / 720 * marked_eq43 h4 (-1) + 1 / 180 * marked_eq43 h4 0 - 103 / 80640 * row410 P + 19
      / 10080 * row411 P + 1 / 1008 * row420 P
  · linear_combination
      1 / 630 * marked_eq43 h4 (-1) - 53 / 1260 * marked_eq43 h4 0 - 1171 / 282240 * row410 P -
      17 / 8820 * row411 P - 61 / 3920 * row420 P
  · linear_combination
      -1 / 10080 * marked_eq43 h4 (-1) - 17 / 2520 * marked_eq43 h4 0 + 1 / 360 * marked_eq44
      h4 (-1) - 1 / 60 * marked_eq44 h4 0 + 1 / 180 * marked_eq44 h4 2 - 3067 / 376320 * row410
      P + 743 / 47040 * row411 P - 7 / 240 * row412 P + 1907 / 70560 * row420 P - 1 / 24 *
      row421 P - 3 / 80 * row430 P
  · linear_combination
      -18 * axis_five - 2083 / 13440 * marked_eq43 h4 (-1) - 9 / 560 * marked_eq43 h4 0 + 169 /
      480 * marked_eq44 h4 (-1) - 189 / 80 * marked_eq44 h4 0 - 71 / 240 * marked_eq44 h4 2 + 5
      / 8 * marked_eq45 h4 (-1) - 1 / 4 * marked_eq45 h4 2 + 12973 / 100352 * row410 P - 42997
      / 62720 * row411 P + 1307 / 960 * row412 P + 123 / 80 * row413 P - 3 / 4 * row414 P + 3 *
      row415 P - 27761 / 18816 * row420 P + 51 / 160 * row421 P + 173 / 40 * row422 P - 9 / 2 *
      row423 P + 6 * row424 P - 821 / 320 * row430 P + 729 / 80 * row431 P - 45 / 4 * row432 P
      + 9 * row433 P + 189 / 10 * row440 P - 21 * row441 P
  · linear_combination
      24 * axis_five + 1397 / 10080 * marked_eq43 h4 (-1) - 179 / 630 * marked_eq43 h4 0 - 23 /
      40 * marked_eq44 h4 (-1) + 59 / 20 * marked_eq44 h4 0 + 7 / 20 * marked_eq44 h4 2 - 5 / 6
      * marked_eq45 h4 (-1) + 1 / 3 * marked_eq45 h4 2 - 37689 / 125440 * row410 P + 9067 /
      9408 * row411 P - 245 / 144 * row412 P - 41 / 20 * row413 P + row414 P - 4 * row415 P +
      12783 / 7840 * row420 P - 19 / 360 * row421 P - 173 / 30 * row422 P + 6 * row423 P - 8 *
      row424 P + 887 / 240 * row430 P - 243 / 20 * row431 P + 15 * row432 P - 12 * row433 P -
      126 / 5 * row440 P + 28 * row441 P
  · linear_combination
      1573 / 26880 * marked_eq43 h4 (-1) - 799 / 1120 * marked_eq43 h4 0 - 1 / 320 *
      marked_eq44 h4 (-1) - 137 / 160 * marked_eq44 h4 0 - 1 / 160 * marked_eq44 h4 2 + 5 / 48
      * marked_eq45 h4 (-1) - 1 / 24 * marked_eq45 h4 2 - 94933 / 3010560 * row410 P - 1041 /
      125440 * row411 P - 167 / 1152 * row412 P + 59 / 160 * row413 P - 3005 / 112896 * row420
      P - 961 / 2880 * row421 P + 157 / 240 * row422 P - 1207 / 1920 * row430 P + 97 / 160 *
      row431 P + 7 / 20 * row440 P
  · linear_combination
      -30 * axis_five - 1991 / 8064 * marked_eq43 h4 (-1) + 3971 / 5040 * marked_eq43 h4 0 +
      307 / 480 * marked_eq44 h4 (-1) - 267 / 80 * marked_eq44 h4 0 - 113 / 240 * marked_eq44
      h4 2 + 25 / 24 * marked_eq45 h4 (-1) - 5 / 12 * marked_eq45 h4 2 + 100181 / 301056 *
      row410 P - 214493 / 188160 * row411 P + 6371 / 2880 * row412 P + 41 / 16 * row413 P - 5 /
      4 * row414 P + 5 * row415 P - 196111 / 94080 * row420 P + 497 / 1440 * row421 P + 173 /
      24 * row422 P - 15 / 2 * row423 P + 10 * row424 P - 4237 / 960 * row430 P + 243 / 16 *
      row431 P - 75 / 4 * row432 P + 15 * row433 P + 63 / 2 * row440 P - 35 * row441 P
  · linear_combination
      216 * axis_five + 10141 / 8064 * marked_eq43 h4 (-1) - 8653 / 5040 * marked_eq43 h4 0 -
      847 / 160 * marked_eq44 h4 (-1) + 7043 / 240 * marked_eq44 h4 0 + 779 / 240 * marked_eq44
      h4 2 - 197 / 24 * marked_eq45 h4 (-1) + 37 / 12 * marked_eq45 h4 2 - 12272017 / 4515840 *
      row410 P + 5127481 / 564480 * row411 P - 15407 / 960 * row412 P - 1483 / 80 * row413 P +
      9 * row414 P - 36 * row415 P + 4450217 / 282240 * row420 P - 27 / 32 * row421 P - 6389 /
      120 * row422 P + 54 * row423 P - 72 * row424 P + 10877 / 320 * row430 P - 8849 / 80 *
      row431 P + 135 * row432 P - 108 * row433 P - 2269 / 10 * row440 P + 252 * row441 P
  · linear_combination
      -22017 / 4480 * marked_eq43 h4 (-1) + 5877 / 560 * marked_eq43 h4 0 - 1447 / 480 *
      marked_eq44 h4 (-1) - 383 / 80 * marked_eq44 h4 0 - 637 / 240 * marked_eq44 h4 2 - 9 / 8
      * marked_eq45 h4 (-1) - 3 / 4 * marked_eq45 h4 2 - 3 * marked_eq46 h4 (-1) - 1584239 /
      501760 * row410 P + 1488863 / 564480 * row411 P + 4543 / 960 * row412 P + 891 / 80 *
      row413 P - 4 * row414 P - 1314049 / 282240 * row420 P + 673 / 96 * row421 P + 531 / 40 *
      row422 P - 2 * row423 P - 93 / 320 * row430 P + 873 / 80 * row431 P + 63 / 10 * row440 P
      - 4 * row441 P

theorem physical_agreement (d : List ℤ) : geometricPsi 4 d = topologicalPsiTheory.psi 4 d :=
  of_top P (solve _ (fixed P) physical_system (evaluate_zero P)) d

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quartic
