import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticRows
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticTests

/-! A rational linear combination of sixteen short genus-five gluing equations
and twelve kernel coefficients recovers the genus-three pivot. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

private theorem cubic (P : PsiTheory) :
    3 * defect P 3 [5, 3] + defect P 3 [4, 4] = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := Cubic.solved P (Cubic.measured_rows P)
  have ht : 3 * defect P 3 [3, 5] = -defect P 3 [4, 4] := by
    simpa [mixedGap,KMZ.mass,backgrounds_zero,backgroundDegrees,signed] using h
  rw [defect_perm P 3 [5,3] [3,5] (by decide),ht,neg_add_cancel]

/-- Weighted discrepancy involving only the original geometric pairings. -/
def weightedResidual : ℝ :=
  864 * residual [6, 5, 5] +
    5184 * residual [7, 5, 4] +
    6912 * residual [7, 6, 3] +
    576 * residual [8, 4, 4] +
    5184 * residual [8, 5, 3] +
    445824 / 7 * residual [8, 6, 2] +
    28224 * residual [9, 4, 3] +
    259200 / 7 * residual [9, 5, 2] -
    24323328 / 35 * residual [9, 6] +
    32256 * residual [10, 3, 3] +
    1272960 / 7 * residual [10, 4, 2] +
    10139904 / 35 * residual [10, 5] +
    5194368 / 7 * residual [11, 3, 2] -
    11418624 / 5 * residual [11, 4] +
    25396416 / 7 * residual [12, 2, 2] -
    40386816 / 7 * residual [12, 3]

set_option maxHeartbeats 5000000 in
-- This certificate cancels all short primitive pairings of genera four and five at once.
theorem defect_eq (P : PsiTheory) : defect P 3 [4, 4] = weightedResidual := by
  unfold weightedResidual
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o,p,q⟩ := short_residuals P
  linear_combination
    5 / 2 * cubic P +
    864 * a + 5184 * b + 6912 * c + 576 * d + 5184 * e +
    445824 / 7 * f + 28224 * g + 259200 / 7 * i - 24323328 / 35 * j +
    32256 * k + 1272960 / 7 * l + 10139904 / 35 * m + 5194368 / 7 * n -
    11418624 / 5 * o + 25396416 / 7 * p - 40386816 / 7 * q -
    93545941 / 8400 * row410 P + 266709 / 35 * row411 P - 70074 / 35 * row412 P +
    684373 / 70 * row420 P - 69768 / 35 * row421 P - 68382 / 35 * row430 P -
    558091 / 8085 * row510 P + 1356197 / 3675 * row511 P - 10116 / 35 * row512 P +
    2707102 / 3675 * row520 P - 9936 / 35 * row521 P - 1908 / 7 * row530 P

theorem weightedResidual_zero (h : Quartic.FromFive) : weightedResidual = 0 := by
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o,p,q⟩ := residuals_zero h
  rw [weightedResidual,a,b,c,d,e,f,g,i,j,k,l,m,n,o,p,q]
  ring

theorem vanish (P : PsiTheory) (h : Quartic.FromFive) : defect P 3 [4, 4] = 0 :=
  (defect_eq P).trans (weightedResidual_zero h)

theorem four_four (h : Quartic.FromFive) : Cubic.FourFour := by
  let P := WP.Analysis.DifferentialPolynomials.topologicalPsiTheory
  rw [← Cubic.agreement_iff_pivot P,Cubic.agreement_iff_pair P]
  exact sub_eq_zero.mp (vanish P h)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
