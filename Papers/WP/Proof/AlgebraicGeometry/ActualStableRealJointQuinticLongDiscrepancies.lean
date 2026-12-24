import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticBoth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticLastUpper
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticLastLoop
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticLastDouble
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticLastCut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticLongMixed

/-! The actual five-entry residuals without any genus-three agreement hypothesis. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal WP.Analysis.DifferentialPolynomials

set_option maxHeartbeats 12000000 in
-- Keep both separating genera in the simultaneous expansions.
theorem long_discrepancies (P : PsiTheory) :
    14 * defect P 5 [6,5,2,2,2] +
      14 * defect P 5 [7,4,2,2,2] +
      504 * defect P 5 [7,5,2,2] -
      1 / 3 * defect P 4 [4,4,2,2,2] -
      7 / 12 * defect P 4 [5,3,2,2,2] -
      46 * defect P 4 [5,4,2,2] -
      359 * defect P 4 [5,5,2] -
      1 / 3 * defect P 4 [6,2,2,2,2] -
      69 / 2 * defect P 4 [6,3,2,2] -
      718 * defect P 4 [6,4,2] -
      2224 * defect P 4 [6,5] -
      37 / 3 * defect P 4 [7,2,2,2] -
      359 * defect P 4 [7,3,2] -
      2224 * defect P 4 [7,4] +
      1 / 90 * defect P 3 [4,4] = residual [7,5,2,2,2] ∧
    14 * defect P 5 [5,5,3,2,2] +
      14 * defect P 5 [6,4,3,2,2] +
      14 * defect P 5 [6,5,2,2,2] +
      336 * defect P 5 [6,5,3,2] -
      5 / 6 * defect P 4 [4,3,3,2,2] -
      1 * defect P 4 [4,4,2,2,2] -
      23 * defect P 4 [4,4,3,2] -
      7 / 4 * defect P 4 [5,3,2,2,2] -
      92 / 3 * defect P 4 [5,3,3,2] -
      681 / 8 * defect P 4 [5,4,2,2] -
      359 * defect P 4 [5,4,3] -
      5539 / 12 * defect P 4 [5,5,2] -
      1 / 3 * defect P 4 [6,2,2,2,2] -
      295 / 8 * defect P 4 [6,3,2,2] -
      359 / 3 * defect P 4 [6,3,3] -
      5539 / 12 * defect P 4 [6,4,2] -
      3076 / 3 * defect P 4 [6,5] +
      2029 / 17280 * defect P 3 [4,4] = residual [6,5,3,2,2] ∧
    14 * defect P 5 [5,4,3,3,2] +
      14 * defect P 5 [6,3,3,3,2] +
      28 * defect P 5 [6,4,3,2,2] +
      168 * defect P 5 [6,4,3,3] -
      1 / 3 * defect P 4 [3,3,3,3,2] -
      13 / 4 * defect P 4 [4,3,3,2,2] -
      46 / 3 * defect P 4 [4,3,3,3] -
      1 * defect P 4 [4,4,2,2,2] -
      135 / 4 * defect P 4 [4,4,3,2] -
      4 * defect P 4 [5,3,2,2,2] -
      989 / 12 * defect P 4 [5,3,3,2] -
      89 / 2 * defect P 4 [5,4,2,2] -
      889 / 4 * defect P 4 [5,4,3] -
      1 * defect P 4 [6,2,2,2,2] -
      1021 / 12 * defect P 4 [6,3,2,2] -
      515 / 2 * defect P 4 [6,3,3] -
      274 * defect P 4 [6,4,2] +
      131 / 1440 * defect P 3 [4,4] = residual [6,4,3,3,2] ∧
    14 * defect P 5 [4,4,4,3,2] +
      28 * defect P 5 [5,4,3,3,2] +
      14 * defect P 5 [5,4,4,2,2] +
      168 * defect P 5 [5,4,4,3] -
      1 * defect P 4 [3,3,3,3,2] -
      23 / 3 * defect P 4 [4,3,3,2,2] -
      46 * defect P 4 [4,3,3,3] -
      7 / 3 * defect P 4 [4,4,2,2,2] -
      951 / 8 * defect P 4 [4,4,3,2] -
      889 / 8 * defect P 4 [4,4,4] -
      5 / 2 * defect P 4 [5,3,2,2,2] -
      763 / 12 * defect P 4 [5,3,3,2] -
      487 / 12 * defect P 4 [5,4,2,2] -
      1171 / 4 * defect P 4 [5,4,3] -
      623 / 1440 * defect P 3 [4,4] = residual [5,4,4,3,2] ∧
    14 * defect P 5 [4,4,3,3,3] +
      14 * defect P 5 [5,3,3,3,3] +
      42 * defect P 5 [5,4,3,3,2] -
      23 / 6 * defect P 4 [3,3,3,3,2] -
      13 * defect P 4 [4,3,3,2,2] -
      421 / 8 * defect P 4 [4,3,3,3] -
      2 * defect P 4 [4,4,2,2,2] -
      129 / 2 * defect P 4 [4,4,3,2] -
      5 * defect P 4 [5,3,2,2,2] -
      727 / 8 * defect P 4 [5,3,3,2] -
      129 / 4 * defect P 4 [5,4,2,2] -
      621 / 4 * defect P 4 [5,4,3] +
      17 / 80 * defect P 3 [4,4] = residual [5,4,3,3,3] ∧
    14 * defect P 5 [5,3,3,3,3] +
      56 * defect P 5 [6,3,3,3,2] -
      17 / 12 * defect P 4 [3,3,3,3,2] -
      6 * defect P 4 [4,3,3,2,2] -
      43 / 2 * defect P 4 [4,3,3,3] -
      8 * defect P 4 [5,3,2,2,2] -
      129 * defect P 4 [5,3,3,2] -
      2 * defect P 4 [6,2,2,2,2] -
      129 * defect P 4 [6,3,2,2] -
      621 / 2 * defect P 4 [6,3,3] +
      7 / 144 * defect P 3 [4,4] = residual [6,3,3,3,3] ∧
    14 * defect P 5 [5,4,4,2,2] +
      28 * defect P 5 [6,4,3,2,2] +
      336 * defect P 5 [6,4,4,2] -
      5 / 3 * defect P 4 [4,3,3,2,2] -
      13 / 12 * defect P 4 [4,4,2,2,2] -
      161 / 3 * defect P 4 [4,4,3,2] -
      359 / 3 * defect P 4 [4,4,4] -
      2 * defect P 4 [5,3,2,2,2] -
      46 * defect P 4 [5,3,3,2] -
      317 / 6 * defect P 4 [5,4,2,2] -
      1436 / 3 * defect P 4 [5,4,3] -
      1 / 2 * defect P 4 [6,2,2,2,2] -
      317 / 6 * defect P 4 [6,3,2,2] -
      718 / 3 * defect P 4 [6,3,3] -
      1141 / 3 * defect P 4 [6,4,2] -
      31 / 144 * defect P 3 [4,4] = residual [6,4,4,2,2] ∧
    14 * defect P 5 [6,4,3,2,2] +
      14 * defect P 5 [7,3,3,2,2] +
      14 * defect P 5 [7,4,2,2,2] +
      336 * defect P 5 [7,4,3,2] -
      5 / 12 * defect P 4 [4,3,3,2,2] -
      1 / 3 * defect P 4 [4,4,2,2,2] -
      23 / 3 * defect P 4 [4,4,3,2] -
      3 / 2 * defect P 4 [5,3,2,2,2] -
      23 * defect P 4 [5,3,3,2] -
      227 / 8 * defect P 4 [5,4,2,2] -
      359 / 3 * defect P 4 [5,4,3] -
      1 * defect P 4 [6,2,2,2,2] -
      499 / 6 * defect P 4 [6,3,2,2] -
      718 / 3 * defect P 4 [6,3,3] -
      5539 / 12 * defect P 4 [6,4,2] -
      763 / 24 * defect P 4 [7,2,2,2] -
      2607 / 4 * defect P 4 [7,3,2] -
      3076 / 3 * defect P 4 [7,4] +
      157 / 2880 * defect P 3 [4,4] = residual [7,4,3,2,2] ∧
    14 * defect P 5 [6,3,3,3,2] +
      42 * defect P 5 [7,3,3,2,2] +
      168 * defect P 5 [7,3,3,3] -
      1 / 12 * defect P 4 [3,3,3,3,2] -
      1 * defect P 4 [4,3,3,2,2] -
      23 / 6 * defect P 4 [4,3,3,3] -
      3 * defect P 4 [5,3,2,2,2] -
      405 / 8 * defect P 4 [5,3,3,2] -
      2 * defect P 4 [6,2,2,2,2] -
      267 / 2 * defect P 4 [6,3,2,2] -
      2667 / 8 * defect P 4 [6,3,3] -
      221 / 4 * defect P 4 [7,2,2,2] -
      822 * defect P 4 [7,3,2] +
      109 / 576 * defect P 3 [4,4] = residual [7,3,3,3,2] ∧
    14 * defect P 5 [7,3,3,2,2] +
      28 * defect P 5 [8,3,2,2,2] +
      336 * defect P 5 [8,3,3,2] -
      1 / 12 * defect P 4 [4,3,3,2,2] -
      2 / 3 * defect P 4 [5,3,2,2,2] -
      23 / 3 * defect P 4 [5,3,3,2] -
      1 * defect P 4 [6,2,2,2,2] -
      227 / 4 * defect P 4 [6,3,2,2] -
      359 / 3 * defect P 4 [6,3,3] -
      135 / 2 * defect P 4 [7,2,2,2] -
      5539 / 6 * defect P 4 [7,3,2] -
      8827 / 12 * defect P 4 [8,2,2] -
      6152 / 3 * defect P 4 [8,3] = residual [8,3,3,2,2] ∧
    14 * defect P 5 [7,4,2,2,2] +
      14 * defect P 5 [8,3,2,2,2] +
      504 * defect P 5 [8,4,2,2] -
      1 / 12 * defect P 4 [4,4,2,2,2] -
      1 / 3 * defect P 4 [5,3,2,2,2] -
      23 / 2 * defect P 4 [5,4,2,2] -
      1 / 2 * defect P 4 [6,2,2,2,2] -
      69 / 2 * defect P 4 [6,3,2,2] -
      359 * defect P 4 [6,4,2] -
      455 / 12 * defect P 4 [7,2,2,2] -
      718 * defect P 4 [7,3,2] -
      2224 * defect P 4 [7,4] -
      1859 / 4 * defect P 4 [8,2,2] -
      2224 * defect P 4 [8,3] = residual [8,4,2,2,2] ∧
    14 * defect P 5 [8,3,2,2,2] +
      14 * defect P 5 [9,2,2,2,2] +
      504 * defect P 5 [9,3,2,2] -
      1 / 12 * defect P 4 [5,3,2,2,2] -
      1 / 3 * defect P 4 [6,2,2,2,2] -
      23 / 2 * defect P 4 [6,3,2,2] -
      319 / 8 * defect P 4 [7,2,2,2] -
      359 * defect P 4 [7,3,2] -
      8411 / 8 * defect P 4 [8,2,2] -
      2224 * defect P 4 [8,3] -
      5300 * defect P 4 [9,2] = residual [9,3,2,2,2] := by
  obtain ⟨sa,sb,sc,sd,se,sf,sg,sh,si,sj,sk,sl,_⟩ := long_first P
  obtain ⟨ua,ub,uc,ud,ue,uf,ug,uh,ui,uj,_⟩ := last_upper P
  obtain ⟨la,lb,lc,ld,le,lf,lg,lh,li,lj,_⟩ := last_loop P
  obtain ⟨da,db,dc,dd,de,df,dg,dh,di,dj,dk,dl,dm,_⟩ := last_double P
  obtain ⟨qa,qb,qc,qd,qe,qf,qg,qh,qi,qj,qk,ql⟩ := long_mixed P
  obtain ⟨uk,ul⟩ := mixed_upper P
  obtain ⟨lk,ll⟩ := mixed_loop P
  obtain ⟨d₁,d₂,d₃⟩ := mixed_double P
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [two_sides P _ (by norm_num),ua,la,sa,qa,da]
    norm_num
    ring
  · rw [two_sides P _ (by norm_num),ub,lb,sb,qb,db,dc]
    norm_num
    ring
  · rw [two_sides P _ (by norm_num),uc,lc,sc,qc,dd]
    norm_num
    ring
  · rw [two_sides P _ (by norm_num),ud,ld,sd,qd,de]
    norm_num
    ring
  · rw [two_sides P _ (by norm_num),ue,le,se,qe,df]
    norm_num
    ring
  · rw [two_sides P _ (by norm_num),uf,lf,sf,qf,dg]
    norm_num
    ring
  · rw [two_sides P _ (by norm_num),ug,lg,sg,qg,dh]
    norm_num
    ring
  · rw [two_sides P _ (by norm_num),uh,lh,sh,qh,di,dj]
    norm_num
    ring
  · rw [two_sides P _ (by norm_num),ui,li,si,qi,dk]
    norm_num
    ring
  · rw [two_sides P _ (by norm_num),uj,lj,sj,qj,dl,dm]
    norm_num
    ring
  · rw [two_sides P _ (by norm_num),uk,lk,sk,qk,d₁]
    norm_num
    ring
  · rw [two_sides P _ (by norm_num),ul,ll,sl,ql,d₂,d₃]
    norm_num
    ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
