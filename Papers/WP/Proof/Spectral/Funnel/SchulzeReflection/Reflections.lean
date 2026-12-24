import Papers.WP.Proof.Spectral.Funnel.SchulzeReflection.Scaling

/-! Actual antiholomorphic GL actions. The three source reflections are
literal matrix isometries, not assigned group generators or surface fields. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.SchulzeReflection
open WP.V5.Task2.CriticalMoving
open scoped MatrixGroups UpperHalfPlane

def mirror3 : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 0; 0, 1]
    (by norm_num [Matrix.det_fin_two])

def mirror2 : GL (Fin 2) ℝ :=
  Matrix.SpecialLinearGroup.toGL (parabolicA 2) * mirror3

def mirror1 (s : ℝ) : GL (Fin 2) ℝ :=
  Matrix.SpecialLinearGroup.toGL (parabolicB (-lowerParameter s)) * mirror3

theorem mirror3_matrix : mirror3.val = !![-1, 0; 0, 1] := rfl
theorem mirror2_matrix : mirror2.val = !![-1, 2; 0, 1] := by
  change !![1, 2; 0, 1] * !![-1, 0; 0, 1] = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem mirror1_matrix (s : ℝ) : (mirror1 s).val = !![-1, 0; -lowerParameter s, 1] := by
  change !![1, 0; -(-lowerParameter s), 1] * !![-1, 0; 0, 1] = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem mirror3_sq : mirror3 * mirror3 = 1 := by
  apply Units.ext
  change !![-1, 0; 0, 1] * !![-1, 0; 0, 1] = (1 : Matrix (Fin 2) (Fin 2) ℝ)
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem mirror2_sq : mirror2 * mirror2 = 1 := by
  apply Units.ext
  change mirror2.val * mirror2.val = (1 : Matrix (Fin 2) (Fin 2) ℝ)
  rw [mirror2_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem mirror1_sq (s : ℝ) : mirror1 s * mirror1 s = 1 := by
  apply Units.ext
  change (mirror1 s).val * (mirror1 s).val = (1 : Matrix (Fin 2) (Fin 2) ℝ)
  rw [mirror1_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Signs of the determinant-minus-one lifts are fixed, so these are exact
GL equalities, stronger than only a projective-action identity. -/
theorem source_gamma1 :
    mirror3 * mirror2 = Matrix.SpecialLinearGroup.toGL (parabolicA 2)⁻¹ := by
  apply Units.ext
  change mirror3.val * mirror2.val = ((parabolicA 2)⁻¹).val
  rw [mirror3_matrix, mirror2_matrix, WP.V5.Spectral.ParabolicPairProof.parabolicA_inv]
  change !![-1, 0; 0, 1] * !![-1, 2; 0, 1] = !![1, -2; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem source_gamma2 (s : ℝ) :
    mirror1 s * mirror3 = Matrix.SpecialLinearGroup.toGL (parabolicB (lowerParameter s))⁻¹ := by
  rw [mirror1, mul_assoc, mirror3_sq, mul_one]
  apply Units.ext
  change (parabolicB (-lowerParameter s)).val = ((parabolicB (lowerParameter s))⁻¹).val
  rw [← zpow_neg_one, WP.V5.Spectral.FunnelWordProof.parabolicB_zpow]
  norm_num

theorem source_gamma3 (s : ℝ) :
    mirror2 * mirror1 s = Matrix.SpecialLinearGroup.toGL
      (parabolicA 2 * parabolicB (lowerParameter s)) := by
  apply Units.ext
  change mirror2.val * (mirror1 s).val = _
  rw [mirror2_matrix, mirror1_matrix]
  change !![-1, 2; 0, 1] * !![-1, 0; -lowerParameter s, 1] =
    !![1, 2; 0, 1] * !![1, 0; -lowerParameter s, 1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [parabolicA, parabolicB, Matrix.mul_apply, Fin.sum_univ_two]

theorem source_relation (s : ℝ) :
    (mirror2 * mirror1 s) * (mirror1 s * mirror3) * (mirror3 * mirror2) = 1 := by
  calc
    _ = mirror2 * (mirror1 s * mirror1 s) * (mirror3 * mirror3) * mirror2 := by group
    _ = 1 := by rw [mirror1_sq, mirror3_sq]; simpa using mirror2_sq

theorem mirror3_apply (z : ℍ) : ((mirror3 • z : ℍ) : ℂ) = -starRingEnd ℂ z := by
  rw [UpperHalfPlane.coe_smul]
  norm_num [UpperHalfPlane.σ, mirror3, Matrix.GeneralLinearGroup.val_det_apply,
    UpperHalfPlane.num, UpperHalfPlane.denom, Matrix.det_fin_two]

theorem mirror2_apply (z : ℍ) : ((mirror2 • z : ℍ) : ℂ) = 2 - starRingEnd ℂ z := by
  rw [UpperHalfPlane.coe_smul]
  rw [UpperHalfPlane.σ]
  have hd : ¬0 < mirror2.det.val := by
    change ¬0 < Matrix.det mirror2.val
    rw [mirror2_matrix]
    norm_num [Matrix.det_fin_two]
  rw [ite_eq_right hd]
  norm_num [UpperHalfPlane.num, UpperHalfPlane.denom, mirror2_matrix]
  rw [map_ofNat]
  ring

end WP.V5.Spectral.SchulzeReflection
