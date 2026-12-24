import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicClutch
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicActual

/-! A single cotangent integral detects the remaining genus-three discrepancy. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.AlgebraicGeometry.MarkedCurves.Clutch
open Descendant

open WP.Analysis.DifferentialPolynomials

private theorem model_54 (P : PsiTheory) : P.psi 3 [0,5,4] = 37 / 48384 := by
  have hl : Lower P 3 :=
    fun j hj => congrFun (Cutting.psi_through_two P (g := j) (by omega))
  have h := numerical_boundary P 3 (by decide) [5,4] (by norm_num)
  rw [← lower_boundary P 3 (by decide) hl, boundary_54] at h
  norm_num at h
  linarith

theorem discrepancy_54 (P : PsiTheory) :
    84 * geometricPsi 3 [0,5,4] - 37 / 576 = 56 * mixedGap P 3 [4,4] 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,h35,_⟩ := solved P (measured_rows P)
  have he := geometricPsi_string 3 [5,4] (by decide)
  have ht := P.string 3 [5,4] (by decide)
  norm_num [Finset.sum_range_succ] at he ht
  rw [geometricPsi_symmetry 3 [5,3] [3,5] (List.Perm.swap _ _ [])] at he
  rw [P.symmetry 3 [5,3] [3,5] (List.Perm.swap _ _ []), model_54] at ht
  simp [mixedGap,KMZ.mass,backgrounds_zero,backgroundDegrees,signed,defect] at h35 ⊢
  linarith only [h35,he,ht]

theorem fourFour_iff_54 : FourFour ↔ geometricPsi 3 [0,5,4] = 37 / 48384 := by
  let P := topologicalPsiTheory
  have ht : mixedGap P 3 [4,4] 0 = 0 ↔ geometricPsi 3 [4,4] = P.psi 3 [4,4] :=
    top_relation P [4,4]
  rw [← agreement_iff_pivot P, agreement_iff_pair, ← ht]
  constructor <;> intro h <;> linarith only [discrepancy_54 P,h]

theorem fourFour_iff_cotangent_54 :
    FourFour ↔ Loop.cotangentTest 3 [5,4] (by decide) = 37 / 6912 := by
  rw [fourFour_iff_54, Loop.cotangentTest_eq _ _ _ (by norm_num),
    geometricPsi_dilaton 3 [0,5,4] (by decide)]
  norm_num
  constructor <;> intro h <;> linarith

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
