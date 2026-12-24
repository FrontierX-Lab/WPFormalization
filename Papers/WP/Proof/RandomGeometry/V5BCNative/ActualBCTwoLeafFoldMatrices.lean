import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafAngleChart
import Papers.WP.Proof.RandomGeometry.V5BCNative.SideDevelopment.Transition

/-! The true two child folds in the unique cubic triangle's projective
frame give the exact trace of their original product. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common SideDevelopment WP.V5.Brownian.BC.Geometry WP.V5.Local

local notation "q" => (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) : SL(2, ℝ) →* PSL2)

private def bcChildFrameSL (j : Fin 3) (c : ℝ) : SL(2, ℝ) :=
  (sideFrameSL 0 * reversalSL c * (sideFrameSL j)⁻¹)⁻¹

private theorem bcChildFrameSL_readout (j : Fin 3) (c : ℝ) :
    q (bcChildFrameSL j c) = developingStep j 0 c := by
  simp only [bcChildFrameSL,developingStep,seamMap,sideFrame,reversal,map_inv,map_mul]
  rfl

def bcChildFoldSL (j : Fin 3) (c : ℝ) : SL(2, ℝ) :=
  bcChildFrameSL j c * leafTranslationSL * (bcChildFrameSL j c)⁻¹

private theorem bcChildFoldSL_readout (j : Fin 3) (c : ℝ) :
    q (bcChildFoldSL j c) = developingStep j 0 c * leafTranslation * (developingStep j 0 c)⁻¹ := by
  rw [bcChildFoldSL,map_mul,map_mul,map_inv,bcChildFrameSL_readout]
  rfl

private theorem relative_bc_child_fold_matrix (c : ℝ) :
    ((reversalSL c)⁻¹ * ((sideFrameSL 0)⁻¹ * leafTranslationSL * sideFrameSL 0) *
      reversalSL c : SL(2, ℝ)).val =
      !![2,Real.exp (-c);-Real.exp c,0] := by
  have hF : (((sideFrameSL 0)⁻¹ * leafTranslationSL * sideFrameSL 0 : SL(2, ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![0,1;-1,2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two,sideFrameSL,leafTranslationSL,Matrix.mul_apply,Fin.sum_univ_two]
  have hA : Real.exp (c / 2) * Real.exp (c / 2) = Real.exp c := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hB : Real.exp (-c / 2) * Real.exp (-c / 2) = Real.exp (-c) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hC : Real.exp (c / 2) * Real.exp (-c / 2) = 1 := by
    rw [← Real.exp_add,show c / 2 + -c / 2 = 0 by ring,Real.exp_zero]
  rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,hF]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two,reversalSL,
      Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,mul_assoc,
      hA,hB,hC,mul_left_comm, mul_comm]

private theorem bcChildFoldSL_reframe (j : Fin 3) (c : ℝ) :
    bcChildFoldSL j c =
      sideFrameSL j * ((reversalSL c)⁻¹ * ((sideFrameSL 0)⁻¹ * leafTranslationSL * sideFrameSL 0) *
        reversalSL c) * (sideFrameSL j)⁻¹ := by
  unfold bcChildFoldSL bcChildFrameSL
  group

theorem bc_left_fold_matrix (y : ℝ) (hy : 0 < y) :
    (bcChildFoldSL 1 (Real.log y)).val = !![-y⁻¹,y+2+y⁻¹;-y⁻¹,2+y⁻¹] := by
  rw [bcChildFoldSL_reframe]
  rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,
    relative_bc_child_fold_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two,sideFrameSL,
      Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,Real.exp_neg,
      Real.exp_log hy,add_comm]

theorem bc_right_fold_matrix (x : ℝ) (hx : 0 < x) :
    (bcChildFoldSL 2 (-Real.log x)).val = !![2,x;-x⁻¹,0] := by
  rw [bcChildFoldSL_reframe]
  simpa [sideFrameSL,Real.exp_neg,Real.exp_log hx]
    using relative_bc_child_fold_matrix (-Real.log x)

theorem bc_root_fold_matrix (r : ℝ) (hr : 0 < r) :
    (bcChildFoldSL 0 (Real.log r)).val = !![-r,r;-r-2-r⁻¹,r+2] := by
  rw [bcChildFoldSL_reframe]
  rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,
    relative_bc_child_fold_matrix]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    norm_num [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two,sideFrameSL,
      Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,Real.exp_neg,Real.exp_log hr]
  all_goals ring

private theorem bc_same_side_step_inverse (j : Fin 3) (c : ℝ) :
    (developingStep j j c)⁻¹ = developingStep j j c := by
  have h (t : ℝ) : (seamMap j j c * seamMap j j c) • sidePoint j t = sidePoint j t := by
    rw [mul_smul,seamMap_smul,seamMap_smul,show c - (c-t) = t by ring]
  have hEq := psl_eq_one_of_fix_two _ (sidePoint j 0) (sidePoint j 1)
    (fun h => zero_ne_one (sidePoint_injective j h)) (h 0) (h 1)
  rw [developingStep,inv_inv]
  exact eq_inv_of_mul_eq_one_right hEq

theorem bc_cubic_child_pair_trace (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Matrix.trace (bcChildFoldSL 1 (Real.log y) * bcChildFoldSL 2 (-Real.log x)).val =
      2 - (x + y + 1)^2 / (x*y) := by
  rw [Matrix.SpecialLinearGroup.coe_mul,bc_left_fold_matrix y hy,bc_right_fold_matrix x hx]
  simp only [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  change (-y⁻¹ * 2 + (y + 2 + y⁻¹) * (-x⁻¹)) + (-y⁻¹ * x + (2 + y⁻¹) * 0) = _
  field_simp [hx.ne',hy.ne']
  ring

private theorem bc_cubic_centres (L : LambdaTriple) (h : L 0 = 1)
    (hx : 0 < L 1) (hy : 0 < L 2) :
    sideCentre L 0 = Real.log (L 1 / L 2) ∧ sideCentre L 1 = Real.log (L 2) ∧
      sideCentre L 2 = -Real.log (L 1) := by
  have hR : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨?_,?_⟩
  · simp only [sideCentre,ite_true,horocycleData,h,one_mul,mul_one]
    rw [Real.log_div (mul_ne_zero hR.ne' hx.ne') hy.ne',
      Real.log_div (mul_ne_zero hR.ne' hy.ne') hx.ne',
      Real.log_mul hR.ne' hx.ne',Real.log_mul hR.ne' hy.ne',Real.log_div hx.ne' hy.ne']
    ring
  constructor
  · simp only [sideCentre,show (1 : Fin 3) ≠ 0 by decide,ite_false,ite_true,horocycleData,h,
      one_mul,mul_one]
    rw [Real.log_div (mul_ne_zero hR.ne' hy.ne') hx.ne',
      Real.log_mul hR.ne' hy.ne',Real.log_div (mul_ne_zero hx.ne' hy.ne') hR.ne',
      Real.log_mul hx.ne' hy.ne']
    ring
  · simp only [sideCentre,show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,
      ite_false,horocycleData,h,one_mul,mul_one]
    rw [Real.log_div (mul_ne_zero hx.ne' hy.ne') hR.ne',Real.log_mul hx.ne' hy.ne',
      Real.log_div (mul_ne_zero hR.ne' hx.ne') hy.ne',Real.log_mul hR.ne' hx.ne']
    ring

/-- Each actual leaf fold in the common cubic triangle frame is given
by the original side-ratio matrix. -/
theorem actual_bc_two_leaf_fold_matrices (p : ℝ × ℝ) (hp : p ∈ actualBCTwoLeafOpenCell)
    (D : DevelopingAtlas (.inl (actualBCTwoLeafTree p))) :
    let t := actualBCTwoLeafTree p
    let v := addressVertex (.inl t) [] (by rfl)
    let vL := addressVertex (.inl t) [false] (by rfl)
    let vR := addressVertex (.inl t) [true] (by rfl)
    let x := vertexLambdas (.inl t) v 1
    let y := vertexLambdas (.inl t) v 2
    q (bcChildFoldSL 0 (Real.log (x/y))) =
        (D.chart v)⁻¹ * foldGenerator D (rootVertex (.inl t)) * D.chart v ∧
      q (bcChildFoldSL 1 (Real.log y)) = (D.chart v)⁻¹ * foldGenerator D vL * D.chart v ∧
      q (bcChildFoldSL 2 (-Real.log x)) = (D.chart v)⁻¹ * foldGenerator D vR * D.chart v := by
  intro t v vL vR x y
  obtain ⟨h₀,h₁,h₂⟩ := actual_bc_two_leaf_root_lambda p
  have hs := Real.sin_pos_of_pos_of_lt_pi (add_pos hp.1 hp.2.1) hp.2.2
  have hx : 0 < x := by
    change 0 < vertexLambdas (.inl t) v 1
    rw [h₁]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.1 (by linarith [hp.2.1,hp.2.2])) hs
  have hy : 0 < y := by
    change 0 < vertexLambdas (.inl t) v 2
    rw [h₂]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 (by linarith [hp.1,hp.2.2])) hs
  obtain ⟨hRoot,hL,hR⟩ := bc_cubic_centres (vertexLambdas (.inl t) v) h₀ hx hy
  let root := rootVertex (.inl t)
  have hAdjRoot : AdjacentSides (.inl t) root 0 v 0 :=
    ⟨rfl,[],rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
  have hAdjL : AdjacentSides (.inl t) v 1 vL 0 :=
    ⟨rfl,[false],rfl,Or.inr ⟨[],false,rfl,rfl,rfl⟩⟩
  have hAdjR : AdjacentSides (.inl t) v 2 vR 0 :=
    ⟨rfl,[true],rfl,Or.inr ⟨[],true,rfl,rfl,rfl⟩⟩
  have hCL : vertexCentre (.inl t) vL 0 = 0 := rfl
  have hCR : vertexCentre (.inl t) vR 0 = 0 := rfl
  have hCRoot : vertexCentre (.inl t) root 0 = 0 := rfl
  have hCvRoot : vertexCentre (.inl t) v 0 = Real.log (x/y) := hRoot
  have hCvL : vertexCentre (.inl t) v 1 = Real.log y := hL
  have hCvR : vertexCentre (.inl t) v 2 = -Real.log x := hR
  have ha := chart_step D v vL 1 0 hAdjL
  have hb := chart_step D v vR 2 0 hAdjR
  have hc := chart_step D root v 0 0 hAdjRoot
  rw [hCvL,hCL,add_zero] at ha
  rw [hCvR,hCR,add_zero] at hb
  rw [hCRoot,hCvRoot,zero_add] at hc
  refine ⟨?_,?_,?_⟩
  · have hr : D.chart root = 1 := D.root_chart
    have hChart : D.chart v = developingStep 0 0 (Real.log (x/y)) := by rw [hc,hr,one_mul]
    have hFold : foldGenerator D (rootVertex (.inl t)) = leafTranslation := by
      change D.chart root * leafTranslation * (D.chart root)⁻¹ = _
      rw [hr,one_mul,inv_one,mul_one]
    simp only [bcChildFoldSL_readout,hChart,hFold,bc_same_side_step_inverse]
  · rw [bcChildFoldSL_readout,foldGenerator,ha]
    group
  · rw [bcChildFoldSL_readout,foldGenerator,hb]
    group

/-- The geometric product is the product of the two actual child
parabolics, after putting the common cubic triangle in its given frame. -/
theorem actual_bc_two_leaf_child_pair_trace (p : ℝ × ℝ) (hp : p ∈ actualBCTwoLeafOpenCell)
    (D : DevelopingAtlas (.inl (actualBCTwoLeafTree p))) :
    let t := actualBCTwoLeafTree p
    let v := addressVertex (.inl t) [] (by rfl)
    let vL := addressVertex (.inl t) [false] (by rfl)
    let vR := addressVertex (.inl t) [true] (by rfl)
    let x := vertexLambdas (.inl t) v 1
    let y := vertexLambdas (.inl t) v 2
    ∃ A : SL(2, ℝ), q A = (D.chart v)⁻¹ * (foldGenerator D vL * foldGenerator D vR) * D.chart v ∧
      Matrix.trace A.val = 2 - (x+y+1)^2 / (x*y) := by
  intro t v vL vR x y
  obtain ⟨_,ha,hb⟩ := actual_bc_two_leaf_fold_matrices p hp D
  change q (bcChildFoldSL 1 (Real.log y)) = (D.chart v)⁻¹ * foldGenerator D vL * D.chart v at ha
  change q (bcChildFoldSL 2 (-Real.log x)) = (D.chart v)⁻¹ * foldGenerator D vR * D.chart v at hb
  obtain ⟨_,h₁,h₂⟩ := actual_bc_two_leaf_root_lambda p
  have hs := Real.sin_pos_of_pos_of_lt_pi (add_pos hp.1 hp.2.1) hp.2.2
  have hx : 0 < x := by
    change 0 < vertexLambdas (.inl t) v 1
    rw [h₁]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.1 (by linarith [hp.2.1,hp.2.2])) hs
  have hy : 0 < y := by
    change 0 < vertexLambdas (.inl t) v 2
    rw [h₂]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 (by linarith [hp.1,hp.2.2])) hs
  refine ⟨bcChildFoldSL 1 (Real.log y) * bcChildFoldSL 2 (-Real.log x),?_,
    bc_cubic_child_pair_trace x y hx hy⟩
  rw [map_mul,ha,hb]
  group

end WP.V5.Brownian.BC.FiniteForestGeometry
