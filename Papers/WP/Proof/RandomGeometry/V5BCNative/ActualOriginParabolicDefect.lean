import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginContactDefect

/-! One actual parabolic orbit gives an identically singular contact defect and cannot
supply three distinct contacts with a positive finite-point affine support. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixGroups Matrix
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

/-- An equal squared first entry in all four genuine relative lower rows makes the
four-contact determinant vanish independently of their distinct horizontal coordinates. -/
theorem actual_origin_four_contact_defect_eq_zero_of_constant_lower_left_square
    (M : Fin 4 → SL(2, ℝ)) (r : ℝ) (h : ∀ i, (M i 1 0) ^ 2 = r) :
    actualOriginFourContactDefect M = 0 := by
  let v : Fin 4 → ℝ := ![1,0,0,-r]
  have hv : actualOriginFourContactMatrix M *ᵥ v = 0 := by
    funext i
    simp only [Matrix.mulVec,actualOriginFourContactMatrix,dotProduct,Fin.sum_univ_four,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,v,
      Pi.zero_apply]
    change (M i 1 0) ^ 2 * 1 + (M i 1 0 * M i 1 1) * 0 +
      (M i 1 1)^2 * 0 + 1 * (-r) = 0
    rw [h i]
    ring
  unfold actualOriginFourContactDefect
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hv (i := (0 : Fin 4))
  apply mem_nonZeroDivisors_of_ne_zero
  norm_num [v]

/-- Four signed translates by one genuine horizontal parabolic orbit always have zero
physical contact determinant. Distinct poles alone do not provide a nonzero witness. -/
theorem actual_origin_contact_defect_of_parabolic_orbit (N : SL(2, ℝ))
    (t : Fin 4 → ℝ) (M : Fin 4 → SL(2, ℝ))
    (hM : ∀ i, M i = N * unipotent (t i) ∨ M i = -(N * unipotent (t i))) :
    actualOriginFourContactDefect M = 0 := by
  apply actual_origin_four_contact_defect_eq_zero_of_constant_lower_left_square M ((N 1 0) ^ 2)
  intro i
  have hN : (N * unipotent (t i)) 1 0 = N 1 0 := by
    norm_num [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,unipotent]
  rcases hM i with h | h
  · simp only [h,hN]
  · simp only [h,Matrix.SpecialLinearGroup.coe_neg,Matrix.neg_apply,hN,neg_sq]

/-- Three distinct horizontal contacts with the same nonzero lower-left square cannot
lie on a genuine finite-point support, which is strictly positive at infinity. -/
theorem actual_origin_no_three_positive_contacts_of_constant_lower_left_square
    (M : Fin 3 → SL(2, ℝ)) (a b c r : ℝ) (hPos : 0 < a + c) (hr : 0 < r)
    (hR : ∀ i, (M i 1 0) ^ 2 = r)
    (hInj : Function.Injective (fun i => -(M i 1 1 / M i 1 0)))
    (hContact : ∀ i, originKleinDecoration (M i) =
      a + b * (originKleinPole (M i)).re + c * (originKleinPole (M i)).im) : False := by
  let x (i : Fin 3) := -(M i 1 1 / M i 1 0)
  have hU (i : Fin 3) : 2 = r * ((a-c) + 2*b*x i + (a+c)*(x i)^2) := by
    have hNe : M i 1 0 ≠ 0 := by
      intro he
      have h := hR i
      rw [he,zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at h
      exact hr.ne' h.symm
    have h := (actual_origin_site_affine_contact_iff (M i) a b c).mp (hContact i)
    have hD : M i 1 1 = -(x i) * M i 1 0 := by
      rw [show x i = _ from rfl,neg_neg,div_mul_cancel₀ _ hNe]
    rw [hD] at h
    calc
      2 = _ := h
      _ = (M i 1 0) ^ 2 * ((a-c) + 2*b*x i + (a+c)*(x i)^2) := by ring
      _ = _ := by rw [hR i]
  have hPair (i j : Fin 3) (hij : i ≠ j) : 2*b + (a+c)*(x i + x j) = 0 := by
    have hEq := mul_left_cancel₀ hr.ne' ((hU i).symm.trans (hU j))
    have hMul : (x i - x j) * (2*b + (a+c)*(x i + x j)) = 0 := by
      linear_combination hEq
    exact (mul_eq_zero.mp hMul).resolve_left (sub_ne_zero.mpr (hInj.ne hij))
  have h₁ := hPair 0 1 (by decide)
  have h₂ := hPair 0 2 (by decide)
  have hMul : (a+c) * (x 1 - x 2) = 0 := by linear_combination h₁ - h₂
  exact (hInj.ne (by decide : (1 : Fin 3) ≠ 2))
    (sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left hPos.ne'))

end WP.V5.Brownian.BC
