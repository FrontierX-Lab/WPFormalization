import Papers.WP.Proof.Local.FlowShears

/-! Two triangular charts for PSL(2,R), and the inversion swapping the two shears. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology Filter
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.ConformalWitness.Hopf
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FrameRight
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCollar

open AxisClassification

def turnSL : SL(2, ℝ) := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩
def turn : PSL2 := QuotientGroup.mk turnSL

theorem project_neg (a : SL(2, ℝ)) :
    (QuotientGroup.mk (-a) : PSL2) = QuotientGroup.mk a := by
  symm
  apply QuotientGroup.eq.mpr
  rw [mul_neg, inv_mul_cancel]
  exact Subgroup.mem_center_iff.mpr fun b => by rw [mul_neg_one, neg_one_mul]

@[simp] theorem turn_mul_turn : turn * turn = 1 := by
  have h : turnSL * turnSL = -1 := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [turnSL, Matrix.mul_apply, Fin.sum_univ_two]
  rw [turn, ← QuotientGroup.mk_mul, h, project_neg, QuotientGroup.mk_one]

theorem turn_shears : turn = up 1 * dn (-1) * up 1 := by
  have h : turnSL = unipotent 1 * lower (-1) * unipotent 1 := by
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [turnSL, unipotent, lower, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [turn, up, dn, ← QuotientGroup.mk_mul, h]

theorem turn_dn (r : ℝ) : turn * dn r = up (-r) * turn := by
  have h : turnSL * lower r = unipotent (-r) * turnSL := by
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [turnSL, unipotent, lower, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [turn, up, dn, ← QuotientGroup.mk_mul, h]

theorem turn_motion (r : ℝ) : turn * motion r = motion (-r) * turn := by
  have h : turnSL * diagonal r = diagonal (-r) * turnSL := by
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [turnSL, diagonal_val, Matrix.mul_apply, Fin.sum_univ_two, neg_div, Real.exp_neg]
  simp only [turn, motion, ← QuotientGroup.mk_mul, h]

private theorem split_pos (a : SL(2, ℝ)) (ha : 0 < a 0 0) :
    (QuotientGroup.mk a : PSL2) =
      dn (a 1 0 / a 0 0) * motion (2 * Real.log (a 0 0)) * up (a 0 1 / a 0 0) := by
  have hd : a 0 0 * a 1 1 - a 0 1 * a 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using a.det_coe
  have h : a = lower (a 1 0 / a 0 0) *
      WP.Geometry.HyperbolicModel.Axial.diagonal (2 * Real.log (a 0 0)) *
      unipotent (a 0 1 / a 0 0) := by
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lower, unipotent, diagonal_val, Matrix.mul_apply, Fin.sum_univ_two,
        Real.exp_log ha, ha.ne'] <;> field_simp
    linarith
  exact congrArg (fun b : SL(2, ℝ) => (QuotientGroup.mk b : PSL2)) h |>.trans (by
    simp only [QuotientGroup.mk_mul, up, dn, motion])

theorem split_at_pivot (a : SL(2, ℝ)) (ha : a 0 0 ≠ 0) :
    (QuotientGroup.mk a : PSL2) =
      dn (a 1 0 / a 0 0) * motion (2 * Real.log |a 0 0|) * up (a 0 1 / a 0 0) := by
  rcases lt_or_gt_of_ne ha with h | h
  · have hh : 0 < (-a) 0 0 := by simpa using h
    simpa [project_neg, abs_of_neg h] using split_pos (-a) hh
  · rw [abs_of_pos h]
    exact split_pos a h

end WP.V5.Local.ConformalWitness.Hopf
