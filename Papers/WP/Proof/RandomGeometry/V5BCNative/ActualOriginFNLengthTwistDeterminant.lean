import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Basic.Real.Basic

/-! Once the original twist contractions give the corresponding length
differentials, the volume is independent of the length-length block. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC

open Matrix

/-- The canonical length-twist contractions give determinant one,
allowing an arbitrary component on pairs of length directions. -/
theorem actual_origin_fn_length_twist_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) :
    (Matrix.fromBlocks B (1 : Matrix ι ι ℝ) (-1) 0).det = 1 := by
  let M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks B 1 (-1) 0
  let F : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks 1 0 1 1
  have hF : F.det = 1 := by
    simp only [F,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one]
  have hP : F*M = Matrix.fromBlocks B 1 (B-1) 1 := by
    simp [F,M,Matrix.fromBlocks_multiply,sub_eq_add_neg]
  have hD : (F*M).det = 1 := by
    rw [hP,Matrix.det_fromBlocks_one₂₂,Matrix.one_mul,sub_sub_cancel,Matrix.det_one]
  rw [Matrix.det_mul,hF,one_mul] at hD
  exact hD

/-- The physical chart's Lebesgue change of variables is determined by
the cubic-block determinant and the true length-twist contractions. -/
theorem actual_origin_fn_jacobian_of_paired_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (J K : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hK : J.transpose * Matrix.fromBlocks B 1 (-1) 0 * J = K)
    (hD : K.det = c ^ 2) : |J.det| = c := by
  have he := congrArg Matrix.det hK
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    actual_origin_fn_length_twist_det, mul_one,hD] at he
  apply (sq_eq_sq₀ (abs_nonneg _) hc).mp
  rw [sq_abs,pow_two]
  exact he

end WP.V5.Brownian.BC
