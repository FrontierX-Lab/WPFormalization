import Papers.WP.Proof.Geometry.NoAsymptoticAxes

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set

namespace WP.Geometry.HyperbolicCollar
open HyperbolicModel.Axial

theorem frame_product_pos (P : SL(2, ℝ)) (hP : 1 < frameSeparation P) :
    0 < (P 0 0 * P 1 0) * (P 0 1 * P 1 1) := by
  have h := frameSeparation_sq P
  nlinarith only [h, hP]

theorem frame_bound_of_translated_vertical_disjoint (P : SL(2, ℝ))
    (hP : 1 < frameSeparation P) (b : ℝ) (hb : 0 < b)
    (hd : Disjoint (range axis) (range (conjugateAxis (P * diagonal b * P⁻¹)))) :
    Real.cosh (b / 2) ≤ frameSeparation P * Real.sinh (b / 2) := by
  let B := P * diagonal b * P⁻¹
  have hv := frameTranslation_val P b
  have h₀₀ : B 0 0 = Real.cosh (b / 2) + frameSeparation P * Real.sinh (b / 2) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hv
  have h₀₁ : B 0 1 = -2 * P 0 0 * P 0 1 * Real.sinh (b / 2) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hv
  have h₁₀ : B 1 0 = 2 * P 1 0 * P 1 1 * Real.sinh (b / 2) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) hv
  have h₁₁ : B 1 1 = Real.cosh (b / 2) - frameSeparation P * Real.sinh (b / 2) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) hv
  have hs : 0 < Real.sinh (b / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hC : 0 < frameSeparation P := lt_trans (by norm_num) hP
  have hh : 0 < Real.cosh (b / 2) + frameSeparation P * Real.sinh (b / 2) := by positivity
  have hn : (B 0 0 * B 1 0) * B 0 1 < 0 := by
    rw [h₀₀, h₁₀, h₀₁]
    have hp := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hh)
      (frame_product_pos P hP)) (sq_pos_of_ne_zero hs.ne')
    convert neg_neg_of_pos hp using 1
    ring
  have h := bottom_right_nonpos_of_disjoint_axes B hd hn
  rw [h₁₁] at h
  linarith

theorem frame_bound_of_diagonal_translate_disjoint (P : SL(2, ℝ))
    (hP : 1 < frameSeparation P) (a : ℝ) (ha : 0 < a)
    (hd : Disjoint (range (conjugateAxis P)) (range (conjugateAxis (diagonal a * P)))) :
    Real.cosh (a / 2) ≤ frameSeparation P * Real.sinh (a / 2) := by
  let B := P⁻¹ * diagonal a * P
  have hv := frame_inverse_conjugate_diagonal_val P a
  have h₀₀ : B 0 0 = Real.cosh (a / 2) + frameSeparation P * Real.sinh (a / 2) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hv
  have h₀₁ : B 0 1 = 2 * P 0 1 * P 1 1 * Real.sinh (a / 2) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hv
  have h₁₀ : B 1 0 = -2 * P 0 0 * P 1 0 * Real.sinh (a / 2) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) hv
  have h₁₁ : B 1 1 = Real.cosh (a / 2) - frameSeparation P * Real.sinh (a / 2) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) hv
  have hs : 0 < Real.sinh (a / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hC : 0 < frameSeparation P := lt_trans (by norm_num) hP
  have hh : 0 < Real.cosh (a / 2) + frameSeparation P * Real.sinh (a / 2) := by positivity
  have hn : (B 0 0 * B 1 0) * B 0 1 < 0 := by
    rw [h₀₀, h₁₀, h₀₁]
    have hp := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hh)
      (frame_product_pos P hP)) (sq_pos_of_ne_zero hs.ne')
    convert neg_neg_of_pos hp using 1
    ring
  have h := bottom_right_nonpos_of_disjoint_axes B (disjoint_conjugated_axes _ _ hd) hn
  rw [h₁₁] at h
  linarith

theorem standard_width_sum_le_frame_distance_of_one_lt (P : SL(2, ℝ))
    (hP : 1 < frameSeparation P) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h₁ : Disjoint (range (conjugateAxis P)) (range (conjugateAxis (diagonal a * P))))
    (h₂ : Disjoint (range axis) (range (conjugateAxis (P * diagonal b * P⁻¹))))
    (ht : 2 ≤ |Matrix.trace (diagonal a * (P * diagonal b * P⁻¹)⁻¹).val|)
    (s t : ℝ) :
    Real.arsinh (1 / Real.sinh (a / 2)) + Real.arsinh (1 / Real.sinh (b / 2)) ≤
      dist (axis s) (conjugateAxis P t) := by
  have hA := frame_bound_of_diagonal_translate_disjoint P hP a ha h₁
  have hB := frame_bound_of_translated_vertical_disjoint P hP b hb h₂
  rw [trace_diagonal_frameTranslation_inv] at ht
  have hC := collar_ratio_le_of_trace _ _ _ _ _ (Real.cosh_pos _)
    (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
    (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_sq_sub_sinh_sq _)
    (Real.cosh_sq_sub_sinh_sq _) hA hB ht
  rw [← cosh_standard_width_add a b ha hb] at hC
  have hd := frameSeparation_cosh_distance P s t
  rw [abs_of_pos (lt_trans (by norm_num) hP)] at hd
  have hcosh := hC.trans hd
  have hw : 0 ≤ Real.arsinh (1 / Real.sinh (a / 2)) +
      Real.arsinh (1 / Real.sinh (b / 2)) := by
    apply add_nonneg <;> apply Real.arsinh_nonneg_iff.mpr <;>
      apply one_div_nonneg.mpr <;> apply Real.sinh_nonneg_iff.mpr <;> linarith
  rwa [Real.cosh_le_cosh, abs_of_nonneg hw, abs_of_nonneg dist_nonneg] at hcosh

end WP.Geometry.HyperbolicCollar
