import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNLengthTwistDeterminant

/-! The volume density is independent of the literal two possible
orientations of each transported physical cuff. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC

open Matrix

/-- A sign on each actual cuff gives the same volume determinant. -/
theorem actual_origin_fn_signed_length_twist_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (s : ι → ℝ) (hs : ∀ i, (s i) ^ 2 = 1) :
    (Matrix.fromBlocks B (Matrix.diagonal s) (-Matrix.diagonal s) 0).det = 1 := by
  let D := Matrix.diagonal s
  let M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks B 1 (-1) 0
  let F : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks 1 0 0 D
  have hF : F.det ^ 2 = 1 := by
    rw [show F.det = D.det by
      simp only [F,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul],
      show D.det = ∏ i, s i from Matrix.det_diagonal,pow_two,←Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    simpa only [pow_two] using hs i
  have hP : F*M*F = Matrix.fromBlocks B D (-D) 0 := by
    simp [F,M,Matrix.fromBlocks_multiply]
  rw [←hP,Matrix.det_mul,Matrix.det_mul,show M.det = 1 from actual_origin_fn_length_twist_det B,
    mul_one,←pow_two,hF]

/-- The literal FN change of variables only depends on the cubical
volume coefficient, even when the physical orientation varies by cuff. -/
theorem actual_origin_fn_jacobian_of_signed_paired_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (s : ι → ℝ) (hs : ∀ i, (s i) ^ 2 = 1)
    (J K : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hK : J.transpose * Matrix.fromBlocks B (Matrix.diagonal s) (-Matrix.diagonal s) 0 * J = K)
    (hD : K.det = c ^ 2) : |J.det| = c := by
  have he := congrArg Matrix.det hK
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    actual_origin_fn_signed_length_twist_det B s hs,mul_one,hD] at he
  apply (sq_eq_sq₀ (abs_nonneg _) hc).mp
  rw [sq_abs,pow_two]
  exact he

end WP.V5.Brownian.BC
