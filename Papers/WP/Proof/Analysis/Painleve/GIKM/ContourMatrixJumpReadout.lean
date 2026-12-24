import Papers.WP.Proof.Analysis.Painleve.GIKM.ContourMatrixDensity
import Mathlib.Data.Matrix.Mul

/-! The bounded matrix multiplication reads the same jump with or without the half phase. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveCauchyActual

open Filter Matrix MeasureTheory
open scoped NNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The bounded product is the ordinary pointwise matrix product almost everywhere. -/
theorem mulContourMatrixJump_ae (u w : ContourMatrixDensity μ) {q : ℝ≥0}
    (hw : ∀ i j, ∀ᵐ x ∂μ, ‖w i j x‖ ≤ q) (i j : Fin 2) :
    ∀ᵐ x ∂μ, mulContourMatrixJump u w hw i j x =
      (Matrix.of (fun i j => u i j x) * Matrix.of (fun i j => w i j x)) i j := by
  rw [show mulContourMatrixJump u w hw i j =
    mulContourDensity (u i 0) (w 0 j) (hw 0 j) + mulContourDensity (u i 1) (w 1 j) (hw 1 j) by
      simp only [mulContourMatrixJump, Fin.sum_univ_two]]
  filter_upwards [Lp.coeFn_add (mulContourDensity (u i 0) (w 0 j) (hw 0 j))
      (mulContourDensity (u i 1) (w 1 j) (hw 1 j)),
    mulContourDensity_ae (u i 0) (w 0 j) (hw 0 j),
    mulContourDensity_ae (u i 1) (w 1 j) (hw 1 j)] with x hAdd h₀ h₁
  rw [hAdd, Pi.add_apply, h₀, h₁, Matrix.mul_apply, Fin.sum_univ_two]
  rfl

/-- Reading a physical jump after multiplication by the same nonzero half phase gives the
corresponding equality of L² densities in the original contour measure. -/
theorem contourMatrixDensity_eq_add_jump_of_phase (f u w : ContourMatrixDensity μ) {q : ℝ≥0}
    (hw : ∀ i j, ∀ᵐ x ∂μ, ‖w i j x‖ ≤ q)
    (phase : X → ℂ) (hPhase : ∀ᵐ x ∂μ, phase x ≠ 0)
    (hJump : ∀ᵐ x ∂μ, ∀ i j, phase x * f i j x =
      ((1 + Matrix.of (fun i j => u i j x)) * (phase x • Matrix.of (fun i j => w i j x))) i j) :
    f = w + mulContourMatrixJump u w hw := by
  funext i j
  apply Lp.ext
  filter_upwards [hPhase, hJump, mulContourMatrixJump_ae u w hw i j,
    Lp.coeFn_add (w i j) (mulContourMatrixJump u w hw i j)] with x hPhase hJump hProd hAdd
  change f i j x = (w i j + mulContourMatrixJump u w hw i j) x
  rw [hAdd, Pi.add_apply, hProd]
  apply mul_left_cancel₀ hPhase
  simpa only [mul_smul_comm, Matrix.smul_apply, smul_eq_mul, add_mul, one_mul, Matrix.add_apply,
    Matrix.of_apply] using hJump i j

end WP.Analysis.PainleveCauchyActual
