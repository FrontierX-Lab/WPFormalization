import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafReferencePants
import Papers.WP.Proof.Geometry.HyperbolicAxisUniqueness
import Papers.WP.Proof.Local.T0.PSLPositiveFrame

/-! The literal remaining cusp product in the two-leaf code is from
the root fold followed by the two ordered child folds. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped MatrixGroups

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open WP.V5.Brownian.BC.Geometry Common OpeningHead
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.BorderedWP.TraceCoordinates (sl_mk_eq_sign)
open WP.Geometry.HyperbolicModel.Axial.Uniqueness

local notation "q" => (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) : SL(2, ℝ) →* PSL2)

/-- The root-left-right cubic product has trace two with its original
parabolic sign. -/
theorem bc_two_leaf_root_child_product_trace (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Matrix.trace (bcChildFoldSL 0 (Real.log (x/y)) *
      (bcChildFoldSL 1 (Real.log y) * bcChildFoldSL 2 (-Real.log x))).val = 2 := by
  rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,
    bc_root_fold_matrix _ (div_pos hx hy),bc_left_fold_matrix _ hy,bc_right_fold_matrix _ hx]
  norm_num [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  field_simp [hx.ne',hy.ne']
  ring

private theorem bc_two_leaf_product_nontrivial (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    q (bcChildFoldSL 0 (Real.log (x/y)) *
      (bcChildFoldSL 1 (Real.log y) * bcChildFoldSL 2 (-Real.log x))) ≠ 1 := by
  let C := bcChildFoldSL 0 (Real.log (x/y))
  let P := bcChildFoldSL 1 (Real.log y) * bcChildFoldSL 2 (-Real.log x)
  have hP : Matrix.trace P.val < -2 := by
    change Matrix.trace (bcChildFoldSL 1 (Real.log y) * bcChildFoldSL 2 (-Real.log x)).val < -2
    rw [bc_cubic_child_pair_trace x y hx hy]
    have h4 : 4 < (x+y+1)^2/(x*y) := by
      apply (lt_div_iff₀ (mul_pos hx hy)).mpr
      nlinarith only [sq_nonneg (x-y),hx,hy]
    linarith
  have hC : Matrix.trace C.val = 2 := by
    change Matrix.trace (bcChildFoldSL 0 (Real.log (x/y))).val = 2
    rw [bc_root_fold_matrix _ (div_pos hx hy),Matrix.trace_fin_two]
    change -(x/y) + (x/y+2) = 2
    ring
  intro h
  change q (C * P) = 1 at h
  rw [map_mul] at h
  have hEq : q P = q C⁻¹ := by rw [map_inv]; exact eq_inv_of_mul_eq_one_right h
  have hEq' : (QuotientGroup.mk P : PSL2) = QuotientGroup.mk C⁻¹ := hEq
  rcases sl_mk_eq_sign _ _ hEq' with h | h
  · rw [h,trace_inv,hC] at hP
    linarith
  · rw [h] at hP
    change Matrix.trace (-(C⁻¹).val) < -2 at hP
    rw [Matrix.trace_neg,trace_inv,hC] at hP
    exact (lt_irrefl _) hP

/-- The corresponding literal deck word is a nonidentity parabolic
in the same atlas as the original separating cuff. -/
theorem actual_bc_two_leaf_root_child_product_parabolic (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (D : DevelopingAtlas (.inl (actualBCTwoLeafTree p))) :
    let t := actualBCTwoLeafTree p
    let _v := addressVertex (.inl t) [] (by rfl)
    let vL := addressVertex (.inl t) [false] (by rfl)
    let vR := addressVertex (.inl t) [true] (by rfl)
    let g := foldGenerator D (rootVertex (.inl t)) * (foldGenerator D vL * foldGenerator D vR)
    g ≠ 1 ∧ ∃ M : SL(2, ℝ), q M = g ∧ Matrix.trace M.val = 2 := by
  intro t v vL vR g
  let x := vertexLambdas (.inl t) v 1
  let y := vertexLambdas (.inl t) v 2
  let A := bcChildFoldSL 1 (Real.log y)
  let B := bcChildFoldSL 2 (-Real.log x)
  let C := bcChildFoldSL 0 (Real.log (x/y))
  obtain ⟨_,h₀,h₁⟩ := actual_bc_two_leaf_root_lambda p
  have hS := Real.sin_pos_of_pos_of_lt_pi (add_pos hp.1 hp.2.1) hp.2.2
  have hx : 0 < x := by
    change 0 < vertexLambdas (.inl t) v 1
    rw [h₀]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.1 (by linarith [hp.2.1,hp.2.2])) hS
  have hy : 0 < y := by
    change 0 < vertexLambdas (.inl t) v 2
    rw [h₁]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 (by linarith [hp.1,hp.2.2])) hS
  obtain ⟨hC,hA,hB⟩ := actual_bc_two_leaf_fold_matrices p hp D
  change q C = (D.chart v)⁻¹ * foldGenerator D (rootVertex (.inl t)) * D.chart v at hC
  change q A = (D.chart v)⁻¹ * foldGenerator D vL * D.chart v at hA
  change q B = (D.chart v)⁻¹ * foldGenerator D vR * D.chart v at hB
  have hg : q (C*(A*B)) = (D.chart v)⁻¹ * g * D.chart v := by
    rw [map_mul,map_mul,hA,hB,hC]
    unfold g
    group
  refine ⟨?_,?_⟩
  · intro he
    apply bc_two_leaf_product_nontrivial x y hx hy
    change q (C*(A*B)) = 1
    rw [hg,he,mul_one,inv_mul_cancel]
  · obtain ⟨V,hV⟩ := QuotientGroup.mk_surjective (D.chart v)
    change q V = D.chart v at hV
    refine ⟨V*(C*(A*B))*V⁻¹,?_,?_⟩
    · rw [map_mul,map_mul,map_inv,hV,hg]
      group
    · rw [WP.Geometry.HyperbolicModel.Axial.trace_conjugate]
      exact bc_two_leaf_root_child_product_trace x y hx hy

end WP.V5.Brownian.BC.FiniteForestGeometry
