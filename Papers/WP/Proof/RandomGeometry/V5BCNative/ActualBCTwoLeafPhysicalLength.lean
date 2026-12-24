import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafFoldMatrices
import Papers.WP.Proof.Local.CoreMarking.Geometry
import Papers.WP.Proof.Geometry.HyperbolicClassification

/-! The original two-child word has the physical minimum displacement
and positive-trace frame read from the actual cubic lambda ratios. -/

noncomputable section
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.FN WP.V5.Local.CoreMarking
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification

theorem actual_bc_two_leaf_child_pair_physicalLength (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (D : DevelopingAtlas (.inl (actualBCTwoLeafTree p))) :
    let t := actualBCTwoLeafTree p
    let v := addressVertex (.inl t) [] (by rfl)
    let vL := addressVertex (.inl t) [false] (by rfl)
    let vR := addressVertex (.inl t) [true] (by rfl)
    let x := vertexLambdas (.inl t) v 1
    let y := vertexLambdas (.inl t) v 2
    let g := foldGenerator D vL * foldGenerator D vR
    physicalLength g = 2 * Real.arcosh (((x+y+1)^2 / (x*y)-2) / 2) ∧
      0 < physicalLength g := by
  intro t v vL vR x y g
  obtain ⟨A,hA,hTr⟩ := actual_bc_two_leaf_child_pair_trace p hp D
  have hTr' : Matrix.trace A.val = 2 - (x+y+1)^2 / (x*y) := hTr
  obtain ⟨_,h₁,h₂⟩ := actual_bc_two_leaf_root_lambda p
  have hSin := Real.sin_pos_of_pos_of_lt_pi (add_pos hp.1 hp.2.1) hp.2.2
  have hx : 0 < x := by
    change 0 < vertexLambdas (.inl t) v 1
    rw [h₁]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.1 (by linarith [hp.2.1,hp.2.2])) hSin
  have hy : 0 < y := by
    change 0 < vertexLambdas (.inl t) v 2
    rw [h₂]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 (by linarith [hp.1,hp.2.2])) hSin
  have h4 : 4 < (x+y+1)^2 / (x*y) := by
    apply (lt_div_iff₀ (mul_pos hx hy)).mpr
    nlinarith only [sq_nonneg (x-y),hx,hy]
  have hAbs : |Matrix.trace A.val| = (x+y+1)^2 / (x*y)-2 := by
    rw [hTr',abs_of_neg (by linarith),neg_sub]
  have hAx : 2 < |Matrix.trace A.val| := by rw [hAbs]; linarith
  have hEq : physicalLength (QuotientGroup.mk A : PSL2) = physicalLength g := by
    change (QuotientGroup.mk A : PSL2) = (D.chart v)⁻¹ * g * D.chart v at hA
    rw [hA]
    simpa only [inv_inv] using physicalLength_conjugate g (D.chart v)⁻¹
  have hLen : 2 * Real.arcosh (|Matrix.trace A.val| / 2) = physicalLength g := by
    exact (translationLength_eq_arcosh A hAx).symm.trans hEq
  rw [hAbs] at hLen
  exact ⟨hLen.symm,hEq ▸ translationLength_pos A hAx⟩

end WP.V5.Brownian.BC.FiniteForestGeometry
