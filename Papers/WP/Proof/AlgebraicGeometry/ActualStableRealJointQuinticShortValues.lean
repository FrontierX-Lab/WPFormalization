import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticShortBranches

/-! Two independent evaluations on the actual upper surface and the genus-four boundary. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal
open WP.Analysis.DifferentialPolynomials

namespace Sixteen

variable (P : PsiTheory)

private theorem numerical_upper :
    upper P.psi = tally (boundary P.psi 5) := by
  unfold upper tally
  simp (disch := norm_num) only [← numerical_boundary P 5 (by decide)]
  norm_num

private theorem measured_numerical :
    tally (boundary P.psi 5) = 2438948101 / 4838400 := by
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o,p,q⟩ := readings P
  norm_num [tally,a,b,c,d,e,f,g,i,j,k,l,m,n,o,p,q]

private theorem upper_sub : upper geometricPsi - upper P.psi = upper (defect P) := by
  unfold upper tally defect
  ring

set_option maxHeartbeats 2400000 in
-- The six short coefficients at genus five cancel the upper discrepancy on their own.
private theorem upper_agreement : upper geometricPsi = upper P.psi := by
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o,p,q⟩ := upper_rows P
  rw [← sub_eq_zero,upper_sub]
  norm_num [upper,tally,a,b,c,d,e,f,g,i,j,k,l,m,n,o,p,q]
  linear_combination
    558091 / 8085 * row510 P - 1356197 / 3675 * row511 P + 10116 / 35 * row512 P -
    2707102 / 3675 * row520 P + 9936 / 35 * row521 P + 1908 / 7 * row530 P

/-- The measured upper integral of the original sixteen rows. -/
theorem upper_value : upper geometricPsi = 2438948101 / 4838400 := by
  let T := topologicalPsiTheory
  rw [upper_agreement T,numerical_upper,measured_numerical]

private theorem four_twice (x y : ℤ) :
    defect P 4 [0,0,x,y] =
      defect P 4 [x-2,y] + 2 * defect P 4 [x-1,y-1] + defect P 4 [x,y-2] := by
  have hn : defect P 4 [-1,x,y] = 0 :=
    defect_vanish P _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))
  have hs (d : List ℤ) :
      defect P 4 (0 :: d) =
        ∑ i ∈ Finset.range d.length, defect P 4 (d.set i (d[i]! - 1)) := by
    have h : WP.Stable 4 d.length := by unfold WP.Stable; omega
    simp only [defect,geometricPsi_string 4 d h,P.string 4 d h,Finset.sum_sub_distrib]
  norm_num [hs,Finset.sum_range_succ,hn,sub_sub]
  ring

private theorem torus_error :
    torusPart (defect P) =
      1080 * defect P 4 [6,5] + 1896 * defect P 4 [7,4] + 5256 * defect P 4 [8,3] := by
  have ha : defect P 4 [0,0,11,2] = 0 :=
    sub_eq_zero.mpr (narrow_agree P 4 _ ((narrow_twos 11 1 (.inr le_rfl)).zeros 2))
  have hb : defect P 4 [0,0,12] = 0 :=
    sub_eq_zero.mpr (narrow_agree P 4 _ ((narrow_twos 12 0 (.inr (by decide))).zeros 2))
  have hc : defect P 4 [9,2] = 0 :=
    sub_eq_zero.mpr (narrow_agree P 4 _ (narrow_twos 9 1 (.inr le_rfl)))
  have hd : defect P 4 [10,1] = 0 := by
    rw [defect_perm P 4 _ [1,10] (by decide),defect,
      geometricPsi_dilaton 4 _ (by decide),P.dilaton 4 _ (by decide)]
    have he : geometricPsi 4 [10] = P.psi 4 [10] := Universal.single P 4 (by decide)
    rw [he,sub_self]
  rw [torusPart,ha,hb]
  norm_num [four_twice,defect_perm P 4 [5,6] [6,5] (by decide),hc,hd]
  ring

private theorem lower_sub :
    (loopPart geometricPsi + branch geometricPsi 1) - (loopPart P.psi + branch P.psi 1) =
      loopPart (defect P) + torusPart (defect P) := by
  rw [torus_actual,torus_model]
  unfold loopPart tally torusPart defect
  ring

set_option maxHeartbeats 2900000 in
-- No genus-three discrepancy is used when cancelling the loop and the torus contribution.
private theorem lower_agreement :
    loopPart geometricPsi + branch geometricPsi 1 = loopPart P.psi + branch P.psi 1 := by
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o,p,q⟩ := loop_rows P
  rw [← sub_eq_zero,lower_sub,torus_error]
  norm_num [loopPart,tally,a,b,c,d,e,f,g,i,j,k,l,m,n,o,p,q]
  linear_combination
    -93545941 / 8400 * row410 P + 266709 / 35 * row411 P - 70074 / 35 * row412 P +
    684373 / 70 * row420 P - 69768 / 35 * row421 P - 68382 / 35 * row430 P

/-- The nonseparating term plus all the one-four splittings, on the actual atlas. -/
theorem lower_value :
    loopPart geometricPsi + branch geometricPsi 1 = 14516767 / 28800 := by
  let T := topologicalPsiTheory
  have h := measured_numerical T
  rw [boundary_sum,two_model] at h
  rw [lower_agreement T]
  linarith only [h]

theorem residual_value :
    weightedResidual = 26249 / 967680 - branch geometricPsi 2 := by
  rw [original_sum,upper_value,lower_value]
  ring

theorem residual_two_integrals :
    weightedResidual =
      67 / 11520 - (3 / 4 * geometricPsi 3 [0,0,5,5] + 6 * geometricPsi 3 [0,0,7,3]) := by
  rw [residual_value,two_actual]
  ring

end Sixteen

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
