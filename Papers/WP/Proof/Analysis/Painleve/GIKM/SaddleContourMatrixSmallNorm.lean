import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleContourBoundaryLinearity
import Papers.WP.Proof.Analysis.Painleve.GIKM.ContourMatrixDensity
import Papers.WP.Proof.Analysis.Painleve.GIKM.ContourSmallNorm

/-! The L² matrix correction on the actual original saddle contour. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Filter MeasureTheory PainleveCauchyActual
open scoped NNReal

abbrev SaddleMatrixDensity := ContourMatrixDensity (volume : Measure ℝ)

/-- The scale-independent bound for the original scalar boundary operators. -/
def saddleBoundaryBound : ℝ≥0 := 1 + 1600 / 3

/-- Apply the actual lower saddle boundary to each matrix entry. -/
def lowerSaddleMatrixBoundary {a : ℝ} (ha : 0 < a)
    (u : SaddleMatrixDensity) : SaddleMatrixDensity :=
  fun i j => lowerSaddleCauchyBoundary ha (u i j)

/-- Apply the actual upper saddle boundary to each matrix entry. -/
def upperSaddleMatrixBoundary {a : ℝ} (ha : 0 < a)
    (u : SaddleMatrixDensity) : SaddleMatrixDensity :=
  fun i j => upperSaddleCauchyBoundary ha (u i j)

private lemma lowerSaddleMatrixBoundary_sub {a : ℝ} (ha : 0 < a) (u v : SaddleMatrixDensity) :
    lowerSaddleMatrixBoundary ha (u - v) =
      lowerSaddleMatrixBoundary ha u - lowerSaddleMatrixBoundary ha v := by
  funext i j
  exact lowerSaddleCauchyBoundary_sub ha (u i j) (v i j)

private lemma norm_lowerSaddleMatrixBoundary_le {a : ℝ} (ha : 0 < a) (u : SaddleMatrixDensity) :
    ‖lowerSaddleMatrixBoundary ha u‖ ≤ (saddleBoundaryBound : ℝ) * ‖u‖ := by
  have h₀ : 0 ≤ (saddleBoundaryBound : ℝ) * ‖u‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg h₀).mpr fun i => (pi_norm_le_iff_of_nonneg h₀).mpr fun j => ?_
  have hEntry : ‖u i j‖ ≤ ‖u‖ := (norm_le_pi_norm (u i) j).trans (norm_le_pi_norm u i)
  have hM : (saddleBoundaryBound : ℝ) = 1 + 1600 / 3 := by norm_num [saddleBoundaryBound]
  exact ((norm_lowerSaddleCauchyBoundary_le ha (u i j)).trans_eq
    (congrArg (fun c : ℝ => c * ‖u i j‖) hM.symm)).trans
      (mul_le_mul_of_nonneg_left hEntry saddleBoundaryBound.coe_nonneg)

/-- The original saddle matrix equation has a unique L² correction whenever
its original geometric bound times the bounded matrix jump is below one. -/
theorem existsUnique_saddle_matrix_small_norm_correction {a : ℝ} (ha : 0 < a)
    (w : SaddleMatrixDensity) {q : ℝ≥0} (hSmall : saddleBoundaryBound * (2 * q) < 1)
    (hw : ∀ i j, ∀ᵐ x ∂volume, ‖w i j x‖ ≤ q) :
    ∃! u : SaddleMatrixDensity, u = lowerSaddleMatrixBoundary ha (w + mulContourMatrixJump u w hw) ∧
      ‖u‖ ≤ (saddleBoundaryBound : ℝ) * ‖w‖ / (1 - (saddleBoundaryBound : ℝ) * (2 * q)) := by
  have h := existsUnique_contour_small_norm_correction
    (lowerSaddleMatrixBoundary ha) (fun u => mulContourMatrixJump u w hw) w hSmall
    (lowerSaddleMatrixBoundary_sub ha) (fun u v => mulContourMatrixJump_sub u v w hw)
    (norm_lowerSaddleMatrixBoundary_le ha) (fun u => by
      simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using norm_mulContourMatrixJump_le u w hw)
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using h

/-- The upper and lower entries of the original whole-contour correction
satisfy the exact affine matrix jump. -/
theorem saddle_matrix_small_norm_fixed_point_jump {a : ℝ} (ha : 0 < a)
    (u w : SaddleMatrixDensity) {q : ℝ≥0} (hw : ∀ i j, ∀ᵐ x ∂volume, ‖w i j x‖ ≤ q)
    (hu : u = lowerSaddleMatrixBoundary ha (w + mulContourMatrixJump u w hw)) :
    upperSaddleMatrixBoundary ha (w + mulContourMatrixJump u w hw) =
      u + w + mulContourMatrixJump u w hw := by
  let p := w + mulContourMatrixJump u w hw
  have hJump : upperSaddleMatrixBoundary ha p - lowerSaddleMatrixBoundary ha p = p := by
    funext i j
    exact upper_sub_lowerSaddleCauchyBoundary ha (p i j)
  calc
    _ = p + lowerSaddleMatrixBoundary ha p := sub_eq_iff_eq_add.mp hJump
    _ = _ := by rw [← hu]; dsimp [p]; abel

end WP.Analysis.PainleveKapaevSaddleActual
