import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicOneGap

/-! The exact error polynomial for a genuine genus-three boundary of arbitrary length. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials

variable (P : PsiTheory)

theorem mixed0 : mixedGap P 3 [0] 7 = 0 :=
  (mixed_iff P 3 [0]).mpr (actual_cusp_kappa P (g := 3) (n := 1) (by decide) (by decide))

theorem one_polynomial (x t : ℝ) :
    (∑ k ∈ Finset.range 8,
      x ^ (7 - k) * (t ^ k / k.factorial) * mixedGap P 3 [k] (7 - k)) =
      -mixedGap P 3 [4,4] 0 / 144 * x ^ 3 * t * (x + t) ^ 3 := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  norm_num [Nat.factorial, mixed0 P, mixed1 P, mixed2 P, mixed3 P, mixed4 P,
    mixed5 P, mixed6 P, mixed7 P]
  ring

def response (t : ℝ) : ℝ :=
  (2 * Real.pi ^ 2) ^ 3 * t * (2 * Real.pi ^ 2 + t) ^ 3 / 144

theorem response_pos {t : ℝ} (ht : 0 < t) : 0 < response t := by
  unfold response
  positivity

theorem physical_error (L : Fin 1 → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (actualWPModuliMeasure 3 1 L Set.univ).toReal - boundaryValue 3 1 L =
      mixedGap P 3 [4,4] 0 * response (L 0 ^ 2 / 2) := by
  rw [Numerical.volume P (by decide) (by decide) L hL,← neg_sub,
    one_gap P (by decide) L, show dimension 3 1 = 7 by decide, one_polynomial]
  unfold response
  ring

theorem four_iff_zero : FourFour ↔ mixedGap P 3 [4,4] 0 = 0 :=
  (agreement_iff_pivot P).symm.trans ((agreement_iff_pair P).trans
    (top_relation P [4,4]).symm)

theorem volume_iff (L : Fin 1 → ℝ) (hL : 0 < L 0) :
    (actualWPModuliMeasure 3 1 L Set.univ).toReal = boundaryValue 3 1 L ↔ FourFour := by
  have ht : 0 < response (L 0 ^ 2 / 2) := response_pos (by positivity)
  have hn (i : Fin 1) : 0 ≤ L i := by rw [Subsingleton.elim i 0]; exact hL.le
  rw [← sub_eq_zero, physical_error topologicalPsiTheory L hn, mul_eq_zero,
    or_iff_left ht.ne', four_iff_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
