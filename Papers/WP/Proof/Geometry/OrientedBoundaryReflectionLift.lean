import Papers.WP.Proof.Geometry.ActualFiniteCutCrossSeamCharts
import Papers.WP.Proof.Geometry.FrameOrientation

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open Axial WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicBoundary

/-- The actual determinant minus one matrix, including its oriented sign. -/
def reflectionLift (P : SL(2, ℝ)) : GL (Fin 2) ℝ :=
  Matrix.SpecialLinearGroup.mapGL ℝ P * UpperHalfPlane.J *
    (Matrix.SpecialLinearGroup.mapGL ℝ P)⁻¹

lemma reflectionLift_det (P : SL(2, ℝ)) : (reflectionLift P).det = -1 := by
  simp [reflectionLift, map_mul]

lemma reflectionLift_sq (P : SL(2, ℝ)) : reflectionLift P * reflectionLift P = 1 := by
  unfold reflectionLift
  calc
    _ = Matrix.SpecialLinearGroup.mapGL ℝ P * (UpperHalfPlane.J * UpperHalfPlane.J) *
        (Matrix.SpecialLinearGroup.mapGL ℝ P)⁻¹ := by group
    _ = 1 := by rw [← pow_two, UpperHalfPlane.J_sq]; group

lemma reflectionLift_action (P : SL(2, ℝ)) (x : ℍ) :
    reflectionLift P • x = frameReflection P x := by
  simp only [reflectionLift, mul_smul, ← map_inv]
  rfl

lemma antidiagonal_re (M : SL(2, ℝ)) (ha : M 0 0 = 0) (hd : M 1 1 = 0) (x : ℍ) :
    (M • x).re = -x.re / ((M 1 0 * x.re)^2 + (M 1 0 * x.im)^2) ∧
      0 < (M 1 0 * x.re)^2 + (M 1 0 * x.im)^2 := by
  have hdet : M 0 1 * M 1 0 = -1 := by
    have he := M.property
    rw [Matrix.det_fin_two, ha, hd] at he
    nlinarith only [he]
  have hc : M 1 0 ≠ 0 := by intro hc; rw [hc, mul_zero] at hdet; norm_num at hdet
  refine ⟨?_, add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero
    (mul_ne_zero hc x.im_pos.ne'))⟩
  rw [specialLinear_smul_re]
  simp only [ha, hd, zero_mul, zero_add, add_zero]
  congr 1
  calc
    M 0 1 * (M 1 0 * x.re) = (M 0 1 * M 1 0) * x.re := by ring
    _ = -x.re := by rw [hdet, neg_one_mul]

/-- The same complete axis and one common positive side rule out the antidiagonal frame. -/
lemma same_axis_positive_diagonal (P Q : SL(2, ℝ))
    (he : range (conjugateAxis P) = range (conjugateAxis Q)) (o : ℍ)
    (hp : 0 < (P⁻¹ • o).re) (hq : 0 < (Q⁻¹ • o).re) :
    (Q⁻¹ * P) 0 1 = 0 ∧ (Q⁻¹ * P) 1 0 = 0 := by
  let M : SL(2, ℝ) := Q⁻¹ * P
  have hm (t : ℝ) : M • axis t ∈ range axis := by
    obtain ⟨s, hs⟩ := he ▸ mem_range_self (f := conjugateAxis P) t
    refine ⟨s, ?_⟩
    have ht := congrArg (fun x : ℍ => Q⁻¹ • x) hs
    simpa only [M, conjugateAxis, mul_smul, inv_smul_smul] using ht
  rcases diagonal_or_antidiagonal_of_diameter M (diameter_of_axis_range M hm) with
    hdiag | ⟨ha, hd⟩
  · exact hdiag
  · have h := antidiagonal_re M ha hd (P⁻¹ • o)
    have heq : M • (P⁻¹ • o) = Q⁻¹ • o := by simp only [M, mul_smul, smul_inv_smul]
    rw [heq] at h
    have hn : (Q⁻¹ • o).re < 0 := h.1 ▸ div_neg_of_neg_of_pos (neg_neg_of_pos hp) h.2
    exact (hq.not_gt hn).elim

/-- Same axis and same genuine C side give literal GL equality, with no hidden sign. -/
theorem reflectionLift_frame_independent (P Q : SL(2, ℝ))
    (he : range (conjugateAxis P) = range (conjugateAxis Q)) (o : ℍ)
    (hp : 0 < (P⁻¹ • o).re) (hq : 0 < (Q⁻¹ • o).re) :
    reflectionLift P = reflectionLift Q := by
  obtain ⟨hb, hc⟩ := same_axis_positive_diagonal P Q he o hp hq
  let M : SL(2, ℝ) := Q⁻¹ * P
  have hbM : M 0 1 = 0 := hb
  have hcM : M 1 0 = 0 := hc
  have hcomm : Matrix.SpecialLinearGroup.mapGL ℝ M * UpperHalfPlane.J =
      UpperHalfPlane.J * Matrix.SpecialLinearGroup.mapGL ℝ M := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, UpperHalfPlane.val_J,
        Matrix.SpecialLinearGroup.mapGL_coe_matrix, hbM, hcM]
  have hP : P = Q * M := by dsimp [M]; group
  rw [hP]
  unfold reflectionLift
  rw [map_mul]
  calc
    _ = Matrix.SpecialLinearGroup.mapGL ℝ Q *
        (Matrix.SpecialLinearGroup.mapGL ℝ M * UpperHalfPlane.J) *
        (Matrix.SpecialLinearGroup.mapGL ℝ M)⁻¹ *
        (Matrix.SpecialLinearGroup.mapGL ℝ Q)⁻¹ := by group
    _ = _ := by rw [hcomm]; group

/-- Same-side coincident frames give the same entire negative halfplane. -/
lemma same_axis_positive_negative_iff (P Q : SL(2, ℝ))
    (he : range (conjugateAxis P) = range (conjugateAxis Q)) (o : ℍ)
    (hp : 0 < (P⁻¹ • o).re) (hq : 0 < (Q⁻¹ • o).re) (x : ℍ) :
    (P⁻¹ • x).re < 0 ↔ (Q⁻¹ • x).re < 0 := by
  let M : SL(2, ℝ) := Q⁻¹ * P
  obtain ⟨hb, hc⟩ := same_axis_positive_diagonal P Q he o hp hq
  change M 0 1 = 0 at hb
  change M 1 0 = 0 at hc
  have hdet : M 0 0 * M 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hb, hc, zero_mul, sub_zero] using M.property
  have hd : M 1 1 ≠ 0 := by intro hd; rw [hd, mul_zero] at hdet; norm_num at hdet
  have heq : (M • (P⁻¹ • x)).re = (P⁻¹ • x).re / (M 1 1)^2 := by
    rw [specialLinear_smul_re]
    simp only [hb, hc, zero_mul, mul_zero, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0)]
    congr 1
    calc
      M 0 0 * (P⁻¹ • x).re * M 1 1 = (M 0 0 * M 1 1) * (P⁻¹ • x).re := by ring
      _ = (P⁻¹ • x).re := by rw [hdet, one_mul]
  have hact : M • (P⁻¹ • x) = Q⁻¹ • x := by simp only [M, mul_smul, smul_inv_smul]
  rw [hact] at heq
  rw [heq, div_lt_iff₀ (sq_pos_of_ne_zero hd), zero_mul]

lemma reflectionLift_covariant (g P : SL(2, ℝ)) :
    reflectionLift (g * P) = Matrix.SpecialLinearGroup.mapGL ℝ g * reflectionLift P *
      (Matrix.SpecialLinearGroup.mapGL ℝ g)⁻¹ := by
  simp only [reflectionLift, map_mul]
  group

/-- A quarter-turn is available whenever the original nonzero side is negative. -/
lemma quarterTurn_inv_positive (x : ℍ) (hx : x.re < 0) :
    0 < (Classification.quarterTurn⁻¹ • x).re := by
  have ha : Classification.quarterTurn⁻¹ 0 0 = 0 := by
    rw [Classification.quarterTurn_inv_val]
    rfl
  have hd : Classification.quarterTurn⁻¹ 1 1 = 0 := by
    rw [Classification.quarterTurn_inv_val]
    rfl
  obtain ⟨he, hp⟩ := antidiagonal_re Classification.quarterTurn⁻¹ ha hd x
  rw [he]
  exact div_pos (neg_pos.mpr hx) hp

end WP.Geometry.HyperbolicModel.ConvexDomain
