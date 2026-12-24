import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticSeed
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticRowsSix

/-! Six-point row once the genus-three pairing is known from mixed tests. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal WP.Analysis.DifferentialPolynomials

variable (P : PsiTheory)

theorem through_three (h : Seed) : Lower P 4 :=
  fun j hj => congrFun
    (Cubic.psi_through_three P ((Cubic.agreement_iff_pivot P).mpr (first_primitive h))
      (g := j) (by omega))

theorem edge_second_zero (h : Seed) (L : List ℤ) :
    edgeSum P 2 L = 0 := by
  have he (d : List ℤ) : defect P (5-2) d = 0 :=
    sub_eq_zero.mpr (through_three P h 3 (by decide) d)
  simp only [edgeSum,edge,he,mul_zero,ite_self,Finset.sum_const_zero]

theorem six_mixed (h : Seed) :
    15 * defect P 5 [3,3,3,3,3,3] +
      75 * defect P 5 [4,3,3,3,3,2] -
      30 * defect P 4 [3,3,3,2,2,2] -
      2265 / 8 * defect P 4 [3,3,3,3,2] -
      10 * defect P 4 [4,3,2,2,2,2] -
      705 / 2 * defect P 4 [4,3,3,2,2] -
      625 * defect P 4 [4,3,3,3] +
      119 / 24 * defect P 3 [4,4] = 0 := by
  have hz : defect P 3 [4,4] = 0 := sub_eq_zero.mpr (through_three P h 3 (by decide) _)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,u⟩ := last_upper P
  obtain ⟨_,_,_,_,_,_,_,_,_,_,l⟩ := last_loop P
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,s⟩ := long_first P
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,d⟩ := last_double P
  have a : residual [4,3,3,3,3,3] = 0 :=
    h.2.2.2.2.2.2.2.2.2.2
  rw [two_sides P _ (by norm_num),u,l,s,d,edge_second_zero P h] at a
  norm_num at a
  rw [hz]
  linear_combination a

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
