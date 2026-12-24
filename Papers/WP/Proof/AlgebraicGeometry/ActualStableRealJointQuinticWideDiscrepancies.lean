import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticBoth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticWideUpper
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticWideLoop
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticWideDouble
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticWideMixed

/-! The actual four-entry residuals without any genus-three agreement hypothesis. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal WP.Analysis.DifferentialPolynomials

set_option maxHeartbeats 12000000 in
-- Keep both separating genera in the simultaneous expansions.
theorem wide_discrepancies (P : PsiTheory) :
    13 * defect P 5 [9,3,2,2] +
      13 * defect P 5 [10,2,2,2] +
      286 * defect P 5 [10,3,2] -
      1 / 12 * defect P 4 [6,3,2,2] -
      1 / 3 * defect P 4 [7,2,2,2] -
      7 * defect P 4 [7,3,2] -
      207 / 8 * defect P 4 [8,2,2] -
      296 / 3 * defect P 4 [8,3] -
      4549 / 12 * defect P 4 [9,2] -
      8939 / 12 * defect P 4 [10] = residual [10,3,2,2] ∧
    13 * defect P 5 [8,4,2,2] +
      13 * defect P 5 [9,3,2,2] +
      286 * defect P 5 [9,4,2] -
      1 / 12 * defect P 4 [5,4,2,2] -
      1 / 3 * defect P 4 [6,3,2,2] -
      7 * defect P 4 [6,4,2] -
      1 / 2 * defect P 4 [7,2,2,2] -
      21 * defect P 4 [7,3,2] -
      296 / 3 * defect P 4 [7,4] -
      289 / 12 * defect P 4 [8,2,2] -
      592 / 3 * defect P 4 [8,3] -
      156 * defect P 4 [9,2] = residual [9,4,2,2] ∧
    13 * defect P 5 [8,3,3,2] +
      26 * defect P 5 [9,3,2,2] +
      143 * defect P 5 [9,3,3] -
      1 / 12 * defect P 4 [5,3,3,2] -
      2 / 3 * defect P 4 [6,3,2,2] -
      7 / 2 * defect P 4 [6,3,3] -
      1 * defect P 4 [7,2,2,2] -
      123 / 4 * defect P 4 [7,3,2] -
      81 / 2 * defect P 4 [8,2,2] -
      727 / 4 * defect P 4 [8,3] -
      895 / 4 * defect P 4 [9,2] = residual [9,3,3,2] ∧
    13 * defect P 5 [7,5,2,2] +
      13 * defect P 5 [8,4,2,2] +
      286 * defect P 5 [8,5,2] -
      5 / 12 * defect P 4 [5,4,2,2] -
      7 * defect P 4 [5,5,2] -
      1 / 2 * defect P 4 [6,3,2,2] -
      21 * defect P 4 [6,4,2] -
      296 / 3 * defect P 4 [6,5] -
      1 / 3 * defect P 4 [7,2,2,2] -
      21 * defect P 4 [7,3,2] -
      592 / 3 * defect P 4 [7,4] -
      31 / 4 * defect P 4 [8,2,2] -
      296 / 3 * defect P 4 [8,3] = residual [8,5,2,2] ∧
    13 * defect P 5 [7,4,3,2] +
      13 * defect P 5 [8,3,3,2] +
      13 * defect P 5 [8,4,2,2] +
      143 * defect P 5 [8,4,3] -
      1 / 12 * defect P 4 [4,4,3,2] -
      1 / 3 * defect P 4 [5,3,3,2] -
      1 / 3 * defect P 4 [5,4,2,2] -
      7 / 2 * defect P 4 [5,4,3] -
      3 / 2 * defect P 4 [6,3,2,2] -
      21 / 2 * defect P 4 [6,3,3] -
      123 / 8 * defect P 4 [6,4,2] -
      1 * defect P 4 [7,2,2,2] -
      133 / 3 * defect P 4 [7,3,2] -
      727 / 8 * defect P 4 [7,4] -
      443 / 24 * defect P 4 [8,2,2] -
      2869 / 24 * defect P 4 [8,3] = residual [8,4,3,2] ∧
    13 * defect P 5 [7,3,3,3] +
      39 * defect P 5 [8,3,3,2] -
      1 / 12 * defect P 4 [4,3,3,3] -
      1 * defect P 4 [5,3,3,2] -
      3 * defect P 4 [6,3,2,2] -
      117 / 8 * defect P 4 [6,3,3] -
      2 * defect P 4 [7,2,2,2] -
      117 / 2 * defect P 4 [7,3,2] -
      117 / 4 * defect P 4 [8,2,2] -
      126 * defect P 4 [8,3] = residual [8,3,3,3] ∧
    13 * defect P 5 [6,6,2,2] +
      13 * defect P 5 [7,5,2,2] +
      286 * defect P 5 [7,6,2] -
      5 / 6 * defect P 4 [5,4,2,2] -
      21 * defect P 4 [5,5,2] -
      5 / 12 * defect P 4 [6,3,2,2] -
      28 * defect P 4 [6,4,2] -
      296 * defect P 4 [6,5] -
      1 / 12 * defect P 4 [7,2,2,2] -
      7 * defect P 4 [7,3,2] -
      296 / 3 * defect P 4 [7,4] +
      1 / 3456 * defect P 3 [4,4] = residual [7,6,2,2] ∧
    13 * defect P 5 [6,5,3,2] +
      13 * defect P 5 [7,4,3,2] +
      13 * defect P 5 [7,5,2,2] +
      143 * defect P 5 [7,5,3] -
      1 / 3 * defect P 4 [4,4,3,2] -
      7 / 12 * defect P 4 [5,3,3,2] -
      4 / 3 * defect P 4 [5,4,2,2] -
      14 * defect P 4 [5,4,3] -
      123 / 8 * defect P 4 [5,5,2] -
      4 / 3 * defect P 4 [6,3,2,2] -
      21 / 2 * defect P 4 [6,3,3] -
      123 / 4 * defect P 4 [6,4,2] -
      727 / 8 * defect P 4 [6,5] -
      1 / 3 * defect P 4 [7,2,2,2] -
      157 / 8 * defect P 4 [7,3,2] -
      727 / 8 * defect P 4 [7,4] +
      1 / 270 * defect P 3 [4,4] = residual [7,5,3,2] ∧
    13 * defect P 5 [6,4,4,2] +
      26 * defect P 5 [7,4,3,2] +
      143 * defect P 5 [7,4,4] -
      3 / 4 * defect P 4 [4,4,3,2] -
      7 / 2 * defect P 4 [4,4,4] -
      1 * defect P 4 [5,3,3,2] -
      1 * defect P 4 [5,4,2,2] -
      21 * defect P 4 [5,4,3] -
      2 * defect P 4 [6,3,2,2] -
      21 * defect P 4 [6,3,3] -
      163 / 6 * defect P 4 [6,4,2] -
      1 / 2 * defect P 4 [7,2,2,2] -
      163 / 6 * defect P 4 [7,3,2] -
      172 / 3 * defect P 4 [7,4] = residual [7,4,4,2] ∧
    13 * defect P 5 [6,4,3,3] +
      13 * defect P 5 [7,3,3,3] +
      26 * defect P 5 [7,4,3,2] -
      5 / 12 * defect P 4 [4,3,3,3] -
      2 / 3 * defect P 4 [4,4,3,2] -
      5 / 2 * defect P 4 [5,3,3,2] -
      1 * defect P 4 [5,4,2,2] -
      39 / 4 * defect P 4 [5,4,3] -
      4 * defect P 4 [6,3,2,2] -
      271 / 12 * defect P 4 [6,3,3] -
      39 / 2 * defect P 4 [6,4,2] -
      1 * defect P 4 [7,2,2,2] -
      425 / 12 * defect P 4 [7,3,2] -
      42 * defect P 4 [7,4] +
      17 / 1440 * defect P 3 [4,4] = residual [7,4,3,3] ∧
    13 * defect P 5 [5,5,4,2] +
      13 * defect P 5 [6,4,4,2] +
      13 * defect P 5 [6,5,3,2] +
      143 * defect P 5 [6,5,4] -
      11 / 6 * defect P 4 [4,4,3,2] -
      21 / 2 * defect P 4 [4,4,4] -
      4 / 3 * defect P 4 [5,3,3,2] -
      23 / 12 * defect P 4 [5,4,2,2] -
      91 / 2 * defect P 4 [5,4,3] -
      163 / 12 * defect P 4 [5,5,2] -
      5 / 6 * defect P 4 [6,3,2,2] -
      21 / 2 * defect P 4 [6,3,3] -
      107 / 6 * defect P 4 [6,4,2] -
      86 / 3 * defect P 4 [6,5] -
      73 / 5760 * defect P 3 [4,4] = residual [6,5,4,2] ∧
    13 * defect P 5 [5,5,3,3] +
      13 * defect P 5 [6,4,3,3] +
      26 * defect P 5 [6,5,3,2] -
      5 / 6 * defect P 4 [4,3,3,3] -
      2 * defect P 4 [4,4,3,2] -
      37 / 12 * defect P 4 [5,3,3,2] -
      3 * defect P 4 [5,4,2,2] -
      117 / 4 * defect P 4 [5,4,3] -
      39 / 2 * defect P 4 [5,5,2] -
      5 / 3 * defect P 4 [6,3,2,2] -
      21 / 2 * defect P 4 [6,3,3] -
      39 / 2 * defect P 4 [6,4,2] -
      42 * defect P 4 [6,5] +
      1 / 288 * defect P 3 [4,4] = residual [6,5,3,3] ∧
    13 * defect P 5 [5,4,4,3] +
      26 * defect P 5 [6,4,3,3] +
      13 * defect P 5 [6,4,4,2] -
      5 / 3 * defect P 4 [4,3,3,3] -
      41 / 12 * defect P 4 [4,4,3,2] -
      39 / 8 * defect P 4 [4,4,4] -
      4 * defect P 4 [5,3,3,2] -
      2 * defect P 4 [5,4,2,2] -
      77 / 3 * defect P 4 [5,4,3] -
      5 / 2 * defect P 4 [6,3,2,2] -
      191 / 12 * defect P 4 [6,3,3] -
      191 / 12 * defect P 4 [6,4,2] -
      49 / 2880 * defect P 3 [4,4] = residual [6,4,4,3] ∧
    13 * defect P 5 [4,4,4,4] +
      39 * defect P 5 [5,4,4,3] -
      5 * defect P 4 [4,3,3,3] -
      17 / 2 * defect P 4 [4,4,3,2] -
      10 * defect P 4 [4,4,4] -
      3 * defect P 4 [5,3,3,2] -
      3 / 2 * defect P 4 [5,4,2,2] -
      37 / 2 * defect P 4 [5,4,3] = residual [5,4,4,4] := by
  obtain ⟨sa,sb,sc,sd,se,sf,sg,sh,si,sj,sk,sl,sm,sn⟩ := wide_first P
  obtain ⟨ua,ub,uc,ud,ue,uf,ug,uh,ui,uj,uk,ul,um,un⟩ := wide_upper P
  obtain ⟨la,lb,lc,ld,le,lf,lg,lh,li,lj,lk,ll,lm,ln⟩ := wide_loop P
  obtain ⟨da,db,dc,dd,de,df,dg,dh,di,dj,dk,dl⟩ := wide_double P
  obtain ⟨qa,qb,qc,qd,qe,qf,qg,qh,qi,qj,qk,ql,qm,qn⟩ := wide_mixed P
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [two_sides P _ (by norm_num),ua,la,sa,qa,dk,dl]
    norm_num
    ring
  · rw [two_sides P _ (by norm_num),ub,lb,sb,qb,dj]
    norm_num
    ring
  · rw [two_sides P _ (by norm_num),uc,lc,sc,qc,di]
    norm_num
    ring
  · rw [two_sides P _ (by norm_num),ud,ld,sd,qd,dh]
    norm_num
    ring
  · rw [two_sides P _ (by norm_num),ue,le,se,qe,dg]
    norm_num
    ring
  · rw [two_sides P _ (by norm_num),uf,lf,sf,qf,df]
    norm_num
    ring
  · rw [two_sides P _ (by norm_num),ug,lg,sg,qg,de]
    norm_num
    ring
  · rw [two_sides P _ (by norm_num),uh,lh,sh,qh,dd]
    norm_num
    ring
  · rw [two_sides P _ (by norm_num),ui,li,si,qi]
    norm_num
    ring
  · rw [two_sides P _ (by norm_num),uj,lj,sj,qj,dc]
    norm_num
    ring
  · rw [two_sides P _ (by norm_num),uk,lk,sk,qk]
    norm_num
    ring
  · rw [two_sides P _ (by norm_num),ul,ll,sl,ql,db]
    norm_num
    ring
  · rw [two_sides P _ (by norm_num),um,lm,sm,qm,da]
    norm_num
    ring
  · rw [two_sides P _ (by norm_num),un,ln,sn,qn]
    norm_num
    ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
