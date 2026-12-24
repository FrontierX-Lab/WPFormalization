import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafAxisWallCrossings

/-! Read the actual finite fold walls by applying their exact developing
steps to the original oriented side parametrizations. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Brownian.BC.Geometry SideDevelopment
open WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Uniqueness

local notation "q" => (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) : SL(2, ℝ) →* PSL2)

private theorem bc_conjugateAxis_range (F : SL(2, ℝ)) :
    range (conjugateAxis F) = {z : ℍ | (F⁻¹ • z).re = 0} := by
  ext z
  change z ∈ range (conjugateAxis F) ↔ (F⁻¹ • z).re = 0
  rw [← mem_range_axis_iff]
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t,by simp [conjugateAxis]⟩
  · rintro ⟨t,ht⟩
    exact ⟨t,by simpa only [conjugateAxis,smul_inv_smul] using congrArg (F • ·) ht⟩

private theorem bc_conjugateAxis_inverse_real (F : SL(2, ℝ)) (z : ℍ) :
    (F⁻¹ • z).re =
      ((F 1 1*z.re - F 0 1)* (F 0 0 - F 1 0*z.re) - F 1 1*F 1 0*z.im^2) /
        ((F 0 0 - F 1 0*z.re)^2 + (F 1 0*z.im)^2) := by
  rw [specialLinear_smul_re]
  rw [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
  norm_num
  congr 1 <;> ring

private theorem bc_conjugateAxis_finite_endpoints (F : SL(2, ℝ))
    (hc : F 1 0 ≠ 0) (hd : F 1 1 ≠ 0) :
    range (conjugateAxis F) = bcSemicircle (F 0 0 / F 1 0) (F 0 1 / F 1 1) := by
  ext z
  rw [bc_conjugateAxis_range]
  change (F⁻¹ • z).re = 0 ↔
    (z.re-F 0 0/F 1 0)*(z.re-F 0 1/F 1 1)+z.im^2 = 0
  rw [bc_conjugateAxis_inverse_real,div_eq_zero_iff,
    or_iff_left (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (mul_ne_zero hc z.im_pos.ne'))).ne']
  constructor <;> intro h
  · field_simp [hc,hd]
    linear_combination -h
  · field_simp [hc,hd] at h
    linear_combination -h

private theorem bc_conjugateAxis_vertical_of_first_infinite (F : SL(2, ℝ))
    (hc : F 1 0 = 0) (hd : F 1 1 ≠ 0) :
    range (conjugateAxis F) = bcVertical (F 0 1 / F 1 1) := by
  have hdet := F.property
  rw [Matrix.det_fin_two] at hdet
  change F 0 0 * F 1 1 - F 0 1 * F 1 0 = 1 at hdet
  rw [hc,mul_zero,sub_zero] at hdet
  have ha : F 0 0 ≠ 0 := by
    intro h
    rw [h,zero_mul] at hdet
    exact zero_ne_one hdet
  ext z
  rw [bc_conjugateAxis_range]
  change (F⁻¹ • z).re = 0 ↔ z.re = F 0 1 / F 1 1
  rw [bc_conjugateAxis_inverse_real,hc]
  simp only [zero_mul,mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
  rw [div_eq_zero_iff,or_iff_left (pow_ne_zero 2 ha),mul_eq_zero,or_iff_left ha,
    sub_eq_zero,eq_div_iff hd,mul_comm]

private theorem bc_conjugateAxis_vertical_of_second_infinite (F : SL(2, ℝ))
    (hc : F 1 0 ≠ 0) (hd : F 1 1 = 0) :
    range (conjugateAxis F) = bcVertical (F 0 0 / F 1 0) := by
  have hdet := F.property
  rw [Matrix.det_fin_two] at hdet
  change F 0 0 * F 1 1 - F 0 1 * F 1 0 = 1 at hdet
  rw [hd,mul_zero,zero_sub] at hdet
  have hb : F 0 1 ≠ 0 := by
    intro h
    rw [h,zero_mul,neg_zero] at hdet
    exact zero_ne_one hdet
  ext z
  rw [bc_conjugateAxis_range]
  change (F⁻¹ • z).re = 0 ↔ z.re = F 0 0 / F 1 0
  rw [bc_conjugateAxis_inverse_real,hd,zero_mul,zero_sub,zero_mul,zero_mul,sub_zero,
    div_eq_zero_iff,or_iff_left (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (mul_ne_zero hc z.im_pos.ne'))).ne',
    mul_eq_zero,or_iff_right (neg_ne_zero.mpr hb)]
  rw [sub_eq_zero,eq_comm (a := F 0 0),mul_comm (F 1 0) z.re, ← eq_div_iff hc]

private def bcLeafWallFrame (j k : Fin 3) (c : ℝ) : SL(2, ℝ) :=
  (sideFrameSL 0 * reversalSL c * (sideFrameSL j)⁻¹)⁻¹ * sideFrameSL k

private theorem bc_developed_side_range_in_frame (j k : Fin 3) (c : ℝ) :
    range (fun t => developingStep j 0 c • sidePoint k t) =
      range (conjugateAxis (bcLeafWallFrame j k c)) := by
  have hFrame : q (bcLeafWallFrame j k c) = developingStep j 0 c * sideFrame k := by
    simp only [bcLeafWallFrame,developingStep,seamMap,sideFrame,reversal,map_mul,map_inv]
    rfl
  have h (t : ℝ) : developingStep j 0 c • sidePoint k t =
      conjugateAxis (bcLeafWallFrame j k c) (-t) := by
    rw [←sideFrame_smul k t,←mul_smul,←hFrame]
    change (QuotientGroup.mk (bcLeafWallFrame j k c) : PSL2) • sidePoint 2 t = _
    rw [mk_smul]
    rfl
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨-t,(h t).symm⟩
  · rintro ⟨t,rfl⟩
    refine ⟨-t,?_⟩
    change developingStep j 0 c • sidePoint k (-t) = _
    rw [h,neg_neg]

private theorem bc_left_fold_wall_one (c : ℝ) :
    (bcLeafWallFrame 1 1 c).val =
      !![Real.exp (-c/2),-Real.exp (-c/2)-Real.exp (c/2);
        Real.exp (-c/2),-Real.exp (-c/2)] := by
  rw [bcLeafWallFrame,mul_inv_rev,mul_inv_rev,inv_inv]
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sideFrameSL,reversalSL,Matrix.SpecialLinearGroup.coe_one,Matrix.adjugate_fin_two,
      Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  all_goals ring

private theorem bc_left_fold_wall_two (c : ℝ) :
    (bcLeafWallFrame 1 2 c).val =
      !![Real.exp (-c/2)+Real.exp (c/2),-Real.exp (c/2);Real.exp (-c/2),0] := by
  rw [bcLeafWallFrame,mul_inv_rev,mul_inv_rev,inv_inv]
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sideFrameSL,reversalSL,Matrix.SpecialLinearGroup.coe_one,Matrix.adjugate_fin_two,
      Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

private theorem bc_right_fold_wall_one (c : ℝ) :
    (bcLeafWallFrame 2 1 c).val =
      !![Real.exp (-c/2),-Real.exp (-c/2);0,Real.exp (c/2)] := by
  rw [bcLeafWallFrame,mul_inv_rev,mul_inv_rev,inv_inv]
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sideFrameSL,reversalSL,Matrix.SpecialLinearGroup.coe_one,Matrix.adjugate_fin_two,
      Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

private theorem bc_right_fold_wall_two (c : ℝ) :
    (bcLeafWallFrame 2 2 c).val =
      !![Real.exp (-c/2),0;-Real.exp (c/2),Real.exp (c/2)] := by
  rw [bcLeafWallFrame,mul_inv_rev,mul_inv_rev,inv_inv]
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sideFrameSL,reversalSL,Matrix.SpecialLinearGroup.coe_one,Matrix.adjugate_fin_two,
      Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

/-- The original left-child fold walls in cubic coordinates are the
finite semicircle with endpoints 1 and 1+y and the vertical at 1+y. -/
theorem bc_left_fold_developed_wall_ranges (y : ℝ) (hy : 0 < y) :
    range (fun t => developingStep 1 0 (Real.log y) • sidePoint 1 t) =
      bcSemicircle 1 (y+1) ∧
    range (fun t => developingStep 1 0 (Real.log y) • sidePoint 2 t) =
      bcVertical (y+1) := by
  let c := Real.log y
  have hb : 0 < Real.exp (-c/2) := Real.exp_pos _
  have hRatio : Real.exp (c/2) / Real.exp (-c/2) = y := by
    rw [←Real.exp_sub,show c/2 - -c/2 = c by ring,Real.exp_log hy]
  rw [bc_developed_side_range_in_frame,bc_developed_side_range_in_frame]
  constructor
  · rw [bc_conjugateAxis_finite_endpoints _ (by rw [bc_left_fold_wall_one]; exact hb.ne')
      (by rw [bc_left_fold_wall_one]; exact neg_ne_zero.mpr hb.ne')]
    rw [bc_left_fold_wall_one]
    congr 1
    · exact div_self hb.ne'
    · change (-Real.exp (-c/2)-Real.exp (c/2)) / (-Real.exp (-c/2)) = _
      rw [sub_div,neg_div_neg_eq,div_neg,hRatio,div_self hb.ne']
      ring
  · rw [bc_conjugateAxis_vertical_of_second_infinite _
      (by rw [bc_left_fold_wall_two]; exact hb.ne') (by rw [bc_left_fold_wall_two]; rfl)]
    rw [bc_left_fold_wall_two]
    congr 1
    change (Real.exp (-c/2)+Real.exp (c/2)) / Real.exp (-c/2) = _
    rw [add_div,div_self hb.ne',hRatio,add_comm]

/-- The original right-child fold walls in cubic coordinates are the
vertical at −x and the finite semicircle with endpoints −x and 0. -/
theorem bc_right_fold_developed_wall_ranges (x : ℝ) (hx : 0 < x) :
    range (fun t => developingStep 2 0 (-Real.log x) • sidePoint 1 t) =
      bcVertical (-x) ∧
    range (fun t => developingStep 2 0 (-Real.log x) • sidePoint 2 t) =
      bcSemicircle (-x) 0 := by
  let c := -Real.log x
  have ha : 0 < Real.exp (c/2) := Real.exp_pos _
  have hRatio : Real.exp (-c/2) / Real.exp (c/2) = x := by
    rw [←Real.exp_sub,show -c/2-c/2 = -c by ring]
    simp only [c,neg_neg,Real.exp_log hx]
  rw [bc_developed_side_range_in_frame,bc_developed_side_range_in_frame]
  constructor
  · rw [bc_conjugateAxis_vertical_of_first_infinite _
      (by rw [bc_right_fold_wall_one]; rfl) (by rw [bc_right_fold_wall_one]; exact ha.ne')]
    rw [bc_right_fold_wall_one]
    congr 1
    change -Real.exp (-c/2) / Real.exp (c/2) = _
    rw [neg_div,hRatio]
  · rw [bc_conjugateAxis_finite_endpoints _
      (by rw [bc_right_fold_wall_two]; exact neg_ne_zero.mpr ha.ne')
      (by rw [bc_right_fold_wall_two]; exact ha.ne')]
    rw [bc_right_fold_wall_two]
    congr 1
    · change Real.exp (-c/2)/(-Real.exp (c/2)) = _
      rw [div_neg,hRatio]
    · exact zero_div _

end WP.V5.Brownian.BC.FiniteForestGeometry
