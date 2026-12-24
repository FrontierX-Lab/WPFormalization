import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginContactDefect

/-! Vanishing of the original physical four-contact determinant is unchanged by
conjugating the ambient frame or recentering the actual origin cusp frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixGroups Matrix

namespace WP.V5.Brownian.BC

private def quadraticFrameAction (A : SL(2, ℝ)) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(A 0 0)^2,A 0 0 * A 0 1,(A 0 1)^2,0;
    2 * A 0 0 * A 1 0,A 0 0 * A 1 1 + A 0 1 * A 1 0,2 * A 0 1 * A 1 1,0;
    (A 1 0)^2,A 1 0 * A 1 1,(A 1 1)^2,0;
    0,0,0,1]

private theorem actual_origin_four_contact_matrix_right_frame
    (M : Fin 4 → SL(2, ℝ)) (A : SL(2, ℝ)) :
    actualOriginFourContactMatrix (fun i => M i * A) =
      actualOriginFourContactMatrix M * quadraticFrameAction A := by
  ext i j
  fin_cases j <;> simp [actualOriginFourContactMatrix,quadraticFrameAction,
    Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_four,Fin.sum_univ_two] <;> ring

/-- The actual contact determinant vanishes in one ambient SL frame exactly when it vanishes
in any other. The transform uses the same right frame for all four sites. -/
theorem actual_origin_four_contact_defect_right_frame_zero_iff
    (M : Fin 4 → SL(2, ℝ)) (A : SL(2, ℝ)) :
    actualOriginFourContactDefect (fun i => M i * A) = 0 ↔ actualOriginFourContactDefect M = 0 := by
  have hForward (L : Fin 4 → SL(2, ℝ)) (B : SL(2, ℝ))
      (h : actualOriginFourContactDefect L = 0) :
      actualOriginFourContactDefect (fun i => L i * B) = 0 := by
    unfold actualOriginFourContactDefect at h ⊢
    rw [actual_origin_four_contact_matrix_right_frame,Matrix.det_mul,h,zero_mul]
  refine ⟨fun h => ?_,hForward M A⟩
  simpa only [mul_inv_cancel_right] using hForward (fun i => M i * A) A⁻¹ h

private theorem actual_origin_four_contact_matrix_upper_frame
    (M : Fin 4 → SL(2, ℝ)) (A : SL(2, ℝ)) (hA : A 1 0 = 0) :
    actualOriginFourContactMatrix (fun i => A * M i) =
      actualOriginFourContactMatrix M * Matrix.diagonal ![(A 1 1)^2,(A 1 1)^2,(A 1 1)^2,1] := by
  have hRow (i : Fin 4) (j : Fin 2) : (A * M i) 1 j = A 1 1 * M i 1 j := by
    simp [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,hA]
  ext i j
  rw [Matrix.mul_diagonal]
  fin_cases j <;> simp [actualOriginFourContactMatrix,hRow] <;> ring

/-- Recentring the same ideal origin by its upper triangular physical frame preserves the
zero locus of the contact determinant, even when the common decoration scale changes. -/
theorem actual_origin_four_contact_defect_upper_origin_frame_zero_iff
    (M : Fin 4 → SL(2, ℝ)) (A : SL(2, ℝ)) (hA : A 1 0 = 0) :
    actualOriginFourContactDefect (fun i => A * M i) = 0 ↔ actualOriginFourContactDefect M = 0 := by
  have hForward (L : Fin 4 → SL(2, ℝ)) (B : SL(2, ℝ)) (hB : B 1 0 = 0)
      (h : actualOriginFourContactDefect L = 0) :
      actualOriginFourContactDefect (fun i => B * L i) = 0 := by
    unfold actualOriginFourContactDefect at h ⊢
    rw [actual_origin_four_contact_matrix_upper_frame L B hB,Matrix.det_mul,h,zero_mul]
  have hInv : A⁻¹ 1 0 = 0 := by simp [Matrix.SpecialLinearGroup.SL2_inv_expl,hA]
  refine ⟨fun h => ?_,hForward M A hA⟩
  simpa only [inv_mul_cancel_left] using hForward (fun i => A * M i) A⁻¹ hInv h

/-- The original determinant zero locus is intrinsic under a common ambient frame, a common
actual origin-frame recentering and independent signed choices of each SL deck representative. -/
theorem actual_origin_four_contact_defect_physical_transport
    (M N : Fin 4 → SL(2, ℝ)) (A B : SL(2, ℝ)) (hB : B 1 0 = 0)
    (hTransport : ∀ i, N i = B * M i * A ∨ N i = -(B * M i * A)) :
    actualOriginFourContactDefect N = 0 ↔ actualOriginFourContactDefect M = 0 := by
  rw [actual_origin_four_contact_defect_sign_invariant (fun i => B * M i * A) N hTransport,
    actual_origin_four_contact_defect_right_frame_zero_iff,
    actual_origin_four_contact_defect_upper_origin_frame_zero_iff M B hB]

end WP.V5.Brownian.BC
