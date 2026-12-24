import Papers.WP.Proof.Geometry.ConjugatedSLGroup
import Papers.WP.Proof.Geometry.EndpointAxisDistance

noncomputable section
open scoped MatrixGroups UpperHalfPlane

namespace WP.Geometry.HyperbolicCollar
open HyperbolicModel.Axial

def frameSeparation (P : SL(2, ℝ)) : ℝ := P 0 0 * P 1 1 + P 0 1 * P 1 0

theorem frameSeparation_sq (P : SL(2, ℝ)) :
    frameSeparation P ^ 2 = 1 + 4 * (P 0 0 * P 1 0) * (P 0 1 * P 1 1) := by
  have hd : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using P.property
  dsimp [frameSeparation]
  nlinarith only [sq_nonneg (P 0 0 * P 1 1 - P 0 1 * P 1 0 - 1),
    congrArg (fun x : ℝ => x ^ 2) hd]

theorem frameTranslation_val (P : SL(2, ℝ)) (b : ℝ) :
    (P * diagonal b * P⁻¹).val =
      !![Real.cosh (b / 2) + frameSeparation P * Real.sinh (b / 2),
        -2 * P 0 0 * P 0 1 * Real.sinh (b / 2);
        2 * P 1 0 * P 1 1 * Real.sinh (b / 2),
        Real.cosh (b / 2) - frameSeparation P * Real.sinh (b / 2)] := by
  have hd : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using P.property
  change P.val * (diagonal b).val * Matrix.adjugate P.val = _
  rw [diagonal_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, frameSeparation, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  · linear_combination ((Real.exp (b / 2) + (Real.exp (b / 2))⁻¹) / 2) * hd
  · ring
  · ring
  · linear_combination ((Real.exp (b / 2) + (Real.exp (b / 2))⁻¹) / 2) * hd

theorem frame_inverse_conjugate_diagonal_val (P : SL(2, ℝ)) (a : ℝ) :
    (P⁻¹ * diagonal a * P).val =
      !![Real.cosh (a / 2) + frameSeparation P * Real.sinh (a / 2),
        2 * P 0 1 * P 1 1 * Real.sinh (a / 2);
        -2 * P 0 0 * P 1 0 * Real.sinh (a / 2),
        Real.cosh (a / 2) - frameSeparation P * Real.sinh (a / 2)] := by
  have h := frameTranslation_val P⁻¹ a
  rw [inv_inv] at h
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frameSeparation, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  all_goals ring_nf
  all_goals simp

theorem trace_diagonal_frameTranslation_inv (P : SL(2, ℝ)) (a b : ℝ) :
    Matrix.trace (diagonal a * (P * diagonal b * P⁻¹)⁻¹).val =
      2 * (Real.cosh (a / 2) * Real.cosh (b / 2) -
        frameSeparation P * Real.sinh (a / 2) * Real.sinh (b / 2)) := by
  change Matrix.trace ((diagonal a).val * Matrix.adjugate (P * diagonal b * P⁻¹).val) = _
  rw [diagonal_val, frameTranslation_val]
  simp [Matrix.trace_fin_two, Matrix.adjugate_fin_two, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  ring

theorem frameSeparation_quarterTurn (P : SL(2, ℝ)) :
    frameSeparation (P * Classification.quarterTurn) = -frameSeparation P := by
  change (P.val * Classification.quarterTurn.val) 0 0 *
      (P.val * Classification.quarterTurn.val) 1 1 +
      (P.val * Classification.quarterTurn.val) 0 1 *
      (P.val * Classification.quarterTurn.val) 1 0 =
      -(P 0 0 * P 1 1 + P 0 1 * P 1 0)
  norm_num [Classification.quarterTurn, Matrix.mul_apply, Fin.sum_univ_two]

theorem frameSeparation_cosh_distance (P : SL(2, ℝ)) (s t : ℝ) :
    |frameSeparation P| ≤ Real.cosh (dist (axis s) (conjugateAxis P t)) := by
  let z := conjugateAxis P t
  have hr : z.re / z.im = P 0 0 * P 1 0 * Real.exp t + P 0 1 * P 1 1 / Real.exp t :=
    smul_axis_re_div_im P t
  have hdist := CyclicCoordinates.transverse_distance_le_dist_axis z s
  have hcosh : Real.cosh (Real.arsinh |z.re / z.im|) ≤ Real.cosh (dist z (axis s)) :=
    Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg (Real.arsinh_nonneg_iff.mpr (abs_nonneg _)),
        abs_of_nonneg dist_nonneg]
      exact hdist)
  have hlow : |frameSeparation P| ≤ Real.cosh (Real.arsinh |z.re / z.im|) := by
    rw [Real.cosh_arsinh, sq_abs, hr]
    have hs := Real.sq_sqrt (show 0 ≤ 1 +
      (P 0 0 * P 1 0 * Real.exp t + P 0 1 * P 1 1 / Real.exp t) ^ 2 by positivity)
    have hi : 1 + (P 0 0 * P 1 0 * Real.exp t + P 0 1 * P 1 1 / Real.exp t) ^ 2 -
        frameSeparation P ^ 2 =
        (P 0 0 * P 1 0 * Real.exp t - P 0 1 * P 1 1 / Real.exp t) ^ 2 := by
      rw [frameSeparation_sq]
      field_simp [Real.exp_ne_zero]
      ring
    nlinarith only [hs, hi, sq_abs (frameSeparation P), abs_nonneg (frameSeparation P),
      Real.sqrt_nonneg (1 + (P 0 0 * P 1 0 * Real.exp t + P 0 1 * P 1 1 / Real.exp t) ^ 2),
      sq_nonneg (P 0 0 * P 1 0 * Real.exp t - P 0 1 * P 1 1 / Real.exp t)]
  simpa only [dist_comm] using hlow.trans hcosh

end WP.Geometry.HyperbolicCollar
