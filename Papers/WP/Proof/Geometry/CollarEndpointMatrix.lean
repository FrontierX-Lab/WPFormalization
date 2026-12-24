import Papers.WP.Proof.Geometry.HyperbolicAxis
import Papers.WP.Proof.Geometry.CollarTraceInequality

noncomputable section
open scoped MatrixGroups UpperHalfPlane

namespace WP.Geometry.HyperbolicCollar
open HyperbolicModel.Axial

/-- A genuine determinant-one frame sending the endpoints `0,∞` of the
vertical axis to `x,y`. The asymmetric column normalization avoids roots. -/
def endpointFrame (x y : ℝ) (hxy : x < y) : SL(2, ℝ) :=
  ⟨!![y / (y - x), x; 1 / (y - x), 1], by
    rw [Matrix.det_fin_two]
    change y / (y - x) * 1 - x * (1 / (y - x)) = 1
    field_simp [sub_ne_zero.mpr hxy.ne']⟩

theorem endpointFrame_inv_val (x y : ℝ) (hxy : x < y) :
    (endpointFrame x y hxy)⁻¹.val =
      !![1, -x; -(1 / (y - x)), y / (y - x)] := by
  change Matrix.adjugate !![y / (y - x), x; 1 / (y - x), 1] = _
  simp [Matrix.adjugate_fin_two]

/-- Actual hyperbolic translation on the semicircle with endpoints `x,y`. -/
def endpointTranslation (x y : ℝ) (hxy : x < y) (b : ℝ) : SL(2, ℝ) :=
  endpointFrame x y hxy * diagonal b * (endpointFrame x y hxy)⁻¹

theorem diagonal_val (a : ℝ) :
    (diagonal a).val = !![Real.exp (a / 2), 0; 0, (Real.exp (a / 2))⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonal, Matrix.SpecialLinearGroup.diag2, Matrix.SpecialLinearGroup.diag2n]

theorem endpointTranslation_val (x y : ℝ) (hxy : x < y) (b : ℝ) :
    (endpointTranslation x y hxy b).val =
      !![Real.cosh (b / 2) + ((x + y) / (y - x)) * Real.sinh (b / 2),
        -(2 * x * y / (y - x)) * Real.sinh (b / 2);
        (2 / (y - x)) * Real.sinh (b / 2),
        Real.cosh (b / 2) - ((x + y) / (y - x)) * Real.sinh (b / 2)] := by
  change (endpointFrame x y hxy).val * (diagonal b).val *
    (endpointFrame x y hxy)⁻¹.val = _
  rw [endpointFrame_inv_val, diagonal_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [endpointFrame, Matrix.mul_apply, Fin.sum_univ_two,
      Real.cosh_eq, Real.sinh_eq, Real.exp_neg] <;>
    field_simp [sub_ne_zero.mpr hxy.ne', Real.exp_ne_zero] <;> ring

/-- The precise trace used by the collar argument, with both axes realized
by actual matrices and with the opposite orientation on the second axis. -/
theorem trace_diagonal_endpointTranslation_inv (x y a b : ℝ) (hxy : x < y) :
    Matrix.trace (diagonal a * (endpointTranslation x y hxy b)⁻¹).val =
      2 * (Real.cosh (a / 2) * Real.cosh (b / 2) -
        ((x + y) / (y - x)) * Real.sinh (a / 2) * Real.sinh (b / 2)) := by
  change Matrix.trace ((diagonal a).val *
    Matrix.adjugate (endpointTranslation x y hxy b).val) = _
  rw [diagonal_val, endpointTranslation_val]
  simp [Matrix.trace_fin_two, Matrix.adjugate_fin_two,
    Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  ring

theorem translationLength_endpointTranslation (x y b : ℝ) (hxy : x < y) :
    translationLength (endpointTranslation x y hxy b) = |b| :=
  translationLength_conjugate_diagonal _ _

theorem endpointFrame_conjugate_diagonal_val (x y a : ℝ) (hxy : x < y) :
    ((endpointFrame x y hxy)⁻¹ * diagonal a * endpointFrame x y hxy).val =
      !![Real.cosh (a / 2) + ((x + y) / (y - x)) * Real.sinh (a / 2),
        2 * x * Real.sinh (a / 2);
        -(2 * y / (y - x) ^ 2) * Real.sinh (a / 2),
        Real.cosh (a / 2) - ((x + y) / (y - x)) * Real.sinh (a / 2)] := by
  change (endpointFrame x y hxy)⁻¹.val * (diagonal a).val *
    (endpointFrame x y hxy).val = _
  rw [endpointFrame_inv_val, diagonal_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [endpointFrame, Matrix.mul_apply, Fin.sum_univ_two,
      Real.cosh_eq, Real.sinh_eq, Real.exp_neg] <;>
    field_simp [sub_ne_zero.mpr hxy.ne', Real.exp_ne_zero] <;> ring

end WP.Geometry.HyperbolicCollar
