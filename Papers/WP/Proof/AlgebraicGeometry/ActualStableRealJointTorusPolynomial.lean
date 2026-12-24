import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFourTransform
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCriterion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! Evaluate the geometric one-holed torus polynomial from the marked and logarithmic classes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting

local notation "D₁" => cohomologyData 1 1

theorem torus_mark :
    (D₁).integral ((D₁).psi 0) = 1 / 24 := by
  let d : Fin 1 → ℕ := fun _ => 1
  have h := mixed_identity (show WP.Stable 1 1 by decide) _ cohomologyData_atlas 0 d
  rw [← geometricPsi_ofFn (show WP.Stable 1 1 by decide)] at h
  rw [mixedIntegral,pow_zero,one_mul,Fin.prod_univ_one] at h
  change (D₁).integral ((D₁).psi 0 ^ 1) = geometricPsi 1 [1] at h
  rw [pow_one] at h
  exact h.trans geometricPsi_base_one

theorem torus_log :
    (D₁).integral (D₁).kappa₁ = 1 / 24 := by
  let P := topologicalPsiTheory
  have h := cohomologyData_transform 1 1 (0 : Fin 1 → ℕ) (by decide) (by decide)
  rw [geometricKappaSum_low_genus (by decide) P,kappaPsiSum_one _ _ _ (by decide)] at h
  simp only [mixedIntegral,Pi.zero_apply,Finset.sum_const_zero,Nat.sub_zero,
    show WP.dimension 1 1 = 1 by rfl,pow_one,pow_zero,Finset.prod_const_one,
    mul_one,Nat.factorial_one,Nat.cast_one,div_one] at h
  change (D₁).integral (D₁).kappa₁ = P.psi 1 [0,2] at h
  rw [h,P.string 1 [2] (by decide)]
  simpa using P.base₁

theorem torus_polynomial (L : Fin 1 → ℝ) :
    boundaryValue 1 1 L = (L 0 ^ 2 + 4 * Real.pi ^ 2) / 48 := by
  unfold boundaryValue
  rw [← physical_shifted_class_integral_eq_boundary_polynomial _ (g := 1) (n := 1)
    (by decide)]
  simp only [show WP.dimension 1 1 = 1 by rfl,pow_one,Nat.factorial_one,Nat.cast_one,
    div_one,(D₁).wolpert,Fin.sum_univ_one,map_add,map_smul,
    smul_eq_mul,torus_mark,torus_log]
  ring

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
