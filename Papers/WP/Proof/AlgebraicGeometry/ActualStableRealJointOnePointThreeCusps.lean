import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointCuspElimination
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointCuspGap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSeedEquivalence

/-! Three measured cusp equalities force the three genuine genus-two intersection values. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint

open WP.External WP.NefFoundations

theorem other_cusps (P : PsiTheory) :
    (5 : ℕ).factorial * cuspBackground (gap P) 2 =
      236 * gap P [4] - 905 * gap P [2,3] + 360 * gap P [2,2,2] ∧
    (6 : ℕ).factorial * cuspBackground (gap P) 3 =
      8291 * gap P [4] - 34554 * gap P [2,3] + 14635 * gap P [2,2,2] := by
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o,p,q,r,s⟩ := reductions P
  constructor
  · rw [cusp_2, a, b, c, d, e, f, g]
    ring
  · rw [cusp_3, i, j, k, l, m, n, o, p, q, r, s]
    ring

theorem three_equations (w : Cutting.CuspReadings) (P : PsiTheory) :
    gap P [4] = 0 ∧ gap P [2,3] = 0 ∧ gap P [2,2,2] = 0 := by
  have h := first_cusp P
  obtain ⟨k,l⟩ := other_cusps P
  rw [cusp_gap_zero w P 1 (by decide), mul_zero] at h
  rw [cusp_gap_zero w P 2 (by decide), mul_zero] at k
  rw [cusp_gap_zero w P 3 (by decide), mul_zero] at l
  exact ⟨by linarith only [h,k,l], by linarith only [h,k,l], by linarith only [h,k,l]⟩

theorem cusp_seed (w : Cutting.CuspReadings) : Descendant.SeedIntegrals := by
  let P := WP.Analysis.DifferentialPolynomials.topologicalPsiTheory
  have h := three_equations w P
  rw [Descendant.seed_values]
  simp only [gap, psi_2_4, psi_2_2_3, psi_2_2_2_2, sub_eq_zero] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint
