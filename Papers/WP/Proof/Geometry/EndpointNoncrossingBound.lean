import Papers.WP.Proof.Geometry.AxisMatrixIntersection

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set

namespace WP.Geometry.HyperbolicCollar
open HyperbolicModel.Axial

theorem endpoint_ratio_pos (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    0 < (x + y) / (y - x) := div_pos (by linarith) (sub_pos.mpr hxy)

/-- Disjointness of the actual vertical axis and its translate by the
second hyperbolic element gives the second numerical collar inequality. -/
theorem endpoint_bound_of_translated_vertical_disjoint (x y b : ℝ)
    (hx : 0 < x) (hxy : x < y) (hb : 0 < b)
    (hd : Disjoint (range axis) (range (conjugateAxis (endpointTranslation x y hxy b)))) :
    Real.cosh (b / 2) ≤ ((x + y) / (y - x)) * Real.sinh (b / 2) := by
  have hy : 0 < y := hx.trans hxy
  have hs : 0 < Real.sinh (b / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hC := endpoint_ratio_pos x y hx hxy
  have he := endpointTranslation_val x y hxy b
  have ha : 0 < endpointTranslation x y hxy b 0 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) he
    simp only [Matrix.cons_val_zero, Matrix.of_apply] at h
    rw [h]
    positivity
  have hc : 0 < endpointTranslation x y hxy b 1 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) he
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    rw [h]
    exact mul_pos (div_pos (by norm_num) (sub_pos.mpr hxy)) hs
  have hbb : endpointTranslation x y hxy b 0 1 < 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) he
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    rw [h]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (by positivity)
      (sub_pos.mpr hxy))) hs
  have hn := bottom_right_nonpos_of_disjoint_axes _ hd
    (mul_neg_of_pos_of_neg (mul_pos ha hc) hbb)
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) he
  dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  rw [h] at hn
  linarith

/-- Disjointness of the second actual axis and its diagonal translate gives
the first numerical collar inequality; this is not an endpoint-order axiom. -/
theorem endpoint_bound_of_diagonal_translate_disjoint (x y a : ℝ)
    (hx : 0 < x) (hxy : x < y) (ha : 0 < a)
    (hd : Disjoint (range (conjugateAxis (endpointFrame x y hxy)))
      (range (conjugateAxis (diagonal a * endpointFrame x y hxy)))) :
    Real.cosh (a / 2) ≤ ((x + y) / (y - x)) * Real.sinh (a / 2) := by
  let B := (endpointFrame x y hxy)⁻¹ * diagonal a * endpointFrame x y hxy
  have hd' := disjoint_conjugated_axes _ _ hd
  have hs : 0 < Real.sinh (a / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hy : 0 < y := hx.trans hxy
  have hC := endpoint_ratio_pos x y hx hxy
  have he := endpointFrame_conjugate_diagonal_val x y a hxy
  have hB00 : 0 < B 0 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) he
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    change 0 < ((_⁻¹ * _ * _) : SL(2, ℝ)) 0 0
    rw [h]
    positivity
  have hB10 : B 1 0 < 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) he
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    change ((_⁻¹ * _ * _) : SL(2, ℝ)) 1 0 < 0
    rw [h]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (by positivity)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy.ne')))) hs
  have hB01 : 0 < B 0 1 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) he
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    change 0 < ((_⁻¹ * _ * _) : SL(2, ℝ)) 0 1
    rw [h]
    positivity
  have hn := bottom_right_nonpos_of_disjoint_axes B hd'
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hB00 hB10) hB01)
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) he
  dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  change ((_⁻¹ * _ * _) : SL(2, ℝ)) 1 1 ≤ 0 at hn
  rw [h] at hn
  linarith

theorem cosh_width_sum_le_endpoint_ratio (x y a b : ℝ)
    (hx : 0 < x) (hxy : x < y) (ha : 0 < a) (hb : 0 < b)
    (h₁ : Disjoint (range (conjugateAxis (endpointFrame x y hxy)))
      (range (conjugateAxis (diagonal a * endpointFrame x y hxy))))
    (h₂ : Disjoint (range axis)
      (range (conjugateAxis (endpointTranslation x y hxy b))))
    (ht : 2 ≤ |Matrix.trace (diagonal a * (endpointTranslation x y hxy b)⁻¹).val|) :
    Real.cosh (Real.arsinh (1 / Real.sinh (a / 2)) +
      Real.arsinh (1 / Real.sinh (b / 2))) ≤ (x + y) / (y - x) := by
  rw [cosh_standard_width_add a b ha hb]
  rw [trace_diagonal_endpointTranslation_inv] at ht
  exact collar_ratio_le_of_trace _ _ _ _ _ (Real.cosh_pos _)
    (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
    (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_sq_sub_sinh_sq _)
    (Real.cosh_sq_sub_sinh_sq _)
    (endpoint_bound_of_diagonal_translate_disjoint x y a hx hxy ha h₁)
    (endpoint_bound_of_translated_vertical_disjoint x y b hx hxy hb h₂) ht

end WP.Geometry.HyperbolicCollar
