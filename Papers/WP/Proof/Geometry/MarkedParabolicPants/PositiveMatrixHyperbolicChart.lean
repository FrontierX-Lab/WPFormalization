import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! An exact linear positive-matrix model for equivariant convex averaging of
the upper-half-plane points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.MarkedPantsFamilyProposal

open Matrix UpperHalfPlane

abbrev RealMatrixTwo := Matrix (Fin 2) (Fin 2) ℝ

/-- Positive determinant-one matrices parameterize the original points. -/
def hyperbolicShape (z : ℍ) : RealMatrixTwo :=
  z.toSL2R.val * z.toSL2R.val.transpose

private theorem sl_stabilizer_mul_transpose (A : SL(2,ℝ)) (h : A • UpperHalfPlane.I = UpperHalfPlane.I) :
    A.val * A.val.transpose = 1 := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ A
  have hG : 0 < G.det.val := by
    change 0 < A.val.det
    rw [A.property]
    norm_num
  have hGfix : G • UpperHalfPlane.I = UpperHalfPlane.I := h
  obtain ⟨hd,hb⟩ := (gl_smul_I_eq_I_iff_of_pos hG).mp hGfix
  change A 0 0 = A 1 1 at hd
  change A 0 1 = - A 1 0 at hb
  have hdet := A.property
  rw [Matrix.det_fin_two,← hd,hb] at hdet
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply,Matrix.one_apply]
  all_goals simp [← hd,hb] <;> nlinarith

theorem hyperbolicShape_smul (A : SL(2,ℝ)) (z : ℍ) :
    hyperbolicShape (A • z) = A.val * hyperbolicShape z * A.val.transpose := by
  let U := (A • z).toSL2R
  let V := z.toSL2R
  let B := U⁻¹ * A * V
  have hB : B • UpperHalfPlane.I = UpperHalfPlane.I := by
    have hV : V • UpperHalfPlane.I = z := toSL2R_smul_I z
    have hU : U • UpperHalfPlane.I = A • z := toSL2R_smul_I (A • z)
    dsimp only [B]
    rw [mul_smul,mul_smul,hV,← hU,inv_smul_smul]
  have hOrth := sl_stabilizer_mul_transpose B hB
  have hUV : A * V = U * B := by dsimp only [B]; group
  have hm : A.val * V.val = U.val * B.val := congrArg Subtype.val hUV
  have hmT := congrArg Matrix.transpose hm
  simp only [Matrix.transpose_mul] at hmT
  change U.val * U.val.transpose = A.val * (V.val * V.val.transpose) * A.val.transpose
  calc
    _ = U.val * (B.val * B.val.transpose) * U.val.transpose := by rw [hOrth,mul_one]
    _ = (U.val * B.val) * (B.val.transpose * U.val.transpose) := by noncomm_ring
    _ = (A.val * V.val) * (V.val.transpose * A.val.transpose) := by rw [hm,hmT]
    _ = _ := by noncomm_ring

theorem hyperbolicShape_posDef (z : ℍ) : (hyperbolicShape z).PosDef := by
  unfold hyperbolicShape
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  apply Matrix.PosDef.mul_conjTranspose_self
  apply Matrix.vecMul_injective_of_isUnit
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [z.toSL2R.property]
  exact isUnit_one

@[simp] theorem hyperbolicShape_det (z : ℍ) : (hyperbolicShape z).det = 1 := by
  rw [hyperbolicShape,Matrix.det_mul,Matrix.det_transpose,z.toSL2R.property,one_mul]

theorem hyperbolicShape_coeffs (z : ℍ) :
    hyperbolicShape z = !![(z.re^2+z.im^2)/z.im,z.re/z.im;z.re/z.im,z.im⁻¹] := by
  have hRootPos : 0 < Real.sqrt z.im := Real.sqrt_pos.mpr z.im_pos
  have hS : (Real.sqrt z.im)^2 = z.im := Real.sq_sqrt z.im_pos.le
  unfold hyperbolicShape
  simp only [coe_toSL2R]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals rw [Matrix.mul_apply,Fin.sum_univ_two]
  · change Real.sqrt z.im * Real.sqrt z.im + (z.re / Real.sqrt z.im) * (z.re / Real.sqrt z.im) =
      (z.re^2 + z.im^2) / z.im
    rw [← pow_two,← pow_two,div_pow,hS]
    field_simp
    exact add_comm _ _
  · change Real.sqrt z.im * 0 + (z.re / Real.sqrt z.im) * (1 / Real.sqrt z.im) = z.re / z.im
    rw [mul_zero,zero_add,div_mul_div_comm,mul_one,← pow_two,hS]
  · change 0 * Real.sqrt z.im + (1 / Real.sqrt z.im) * (z.re / Real.sqrt z.im) = z.re / z.im
    rw [zero_mul,zero_add,div_mul_div_comm,one_mul,← pow_two,hS]
  · change 0 * 0 + (1 / Real.sqrt z.im) * (1 / Real.sqrt z.im) = z.im⁻¹
    rw [zero_mul,zero_add,div_mul_div_comm,mul_one,← pow_two,hS,one_div]

/-- Recover the actual upper-half-plane point of a positive matrix. -/
def pointOfPositiveMatrix (B : RealMatrixTwo) (hB : B.PosDef) : ℍ :=
  ⟨⟨B 0 1 / B 1 1,Real.sqrt B.det / B 1 1⟩,
    div_pos (Real.sqrt_pos.mpr hB.det_pos) hB.diag_pos⟩

@[simp] theorem pointOfPositiveMatrix_hyperbolicShape (z : ℍ) :
    pointOfPositiveMatrix (hyperbolicShape z) (hyperbolicShape_posDef z) = z := by
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change (hyperbolicShape z) 0 1 / (hyperbolicShape z) 1 1 = z.re
    rw [hyperbolicShape_coeffs]
    change (z.re / z.im) / z.im⁻¹ = z.re
    field_simp
  · change Real.sqrt (hyperbolicShape z).det / (hyperbolicShape z) 1 1 = z.im
    rw [hyperbolicShape_det,Real.sqrt_one,hyperbolicShape_coeffs]
    change 1 / z.im⁻¹ = z.im
    simp

theorem hyperbolicShape_injective : Function.Injective hyperbolicShape := by
  intro z w h
  have hz := pointOfPositiveMatrix_hyperbolicShape z
  have hw := pointOfPositiveMatrix_hyperbolicShape w
  change pointOfPositiveMatrix (hyperbolicShape z) _ = _ at hz
  exact hz.symm.trans ((by congr : pointOfPositiveMatrix (hyperbolicShape z) _ =
    pointOfPositiveMatrix (hyperbolicShape w) _).trans hw)

theorem hyperbolicShape_pointOfPositiveMatrix (B : RealMatrixTwo) (hB : B.PosDef) :
    hyperbolicShape (pointOfPositiveMatrix B hB) = (Real.sqrt B.det)⁻¹ • B := by
  have hpos : 0 < B 1 1 := hB.diag_pos
  have hdet : 0 < B.det := hB.det_pos
  have hS : 0 < Real.sqrt B.det := Real.sqrt_pos.mpr hdet
  have hS2 : (Real.sqrt B.det)^2 = B.det := Real.sq_sqrt hdet.le
  have hSym := hB.isHermitian
  have hsym : B 1 0 = B 0 1 := by
    have h := congrArg (fun A : RealMatrixTwo => A 0 1) hSym
    simpa using h
  rw [hyperbolicShape_coeffs]
  ext i j
  fin_cases i <;> fin_cases j
  · change ((B 0 1 / B 1 1)^2 + (Real.sqrt B.det / B 1 1)^2) /
      (Real.sqrt B.det / B 1 1) = (Real.sqrt B.det)⁻¹ * B 0 0
    rw [div_pow,div_pow,hS2,Matrix.det_fin_two,hsym]
    field_simp
    ring
  · change (B 0 1 / B 1 1) / (Real.sqrt B.det / B 1 1) = (Real.sqrt B.det)⁻¹ * B 0 1
    field_simp
  · change (B 0 1 / B 1 1) / (Real.sqrt B.det / B 1 1) = (Real.sqrt B.det)⁻¹ * B 1 0
    rw [hsym]
    field_simp
  · change (Real.sqrt B.det / B 1 1)⁻¹ = (Real.sqrt B.det)⁻¹ * B 1 1
    simp [div_eq_mul_inv,mul_comm]

theorem pointOfPositiveMatrix_smul (c : ℝ) (hc : 0 < c) (B : RealMatrixTwo) (hB : B.PosDef) :
    pointOfPositiveMatrix (c • B) (hB.smul hc) = pointOfPositiveMatrix B hB := by
  have h := hB.det_pos
  have he : (c • B).det = c^2 * B.det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  have hRoot : Real.sqrt (c • B).det = c * Real.sqrt B.det := by
    rw [he,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc.le]
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change (c * B 0 1) / (c * B 1 1) = B 0 1 / B 1 1
    rw [mul_div_mul_left _ _ hc.ne']
  · change Real.sqrt (c • B).det / (c * B 1 1) = Real.sqrt B.det / B 1 1
    rw [hRoot,mul_div_mul_left _ _ hc.ne']

theorem pointOfPositiveMatrix_conjugate (A : SL(2,ℝ)) (B : RealMatrixTwo) (hB : B.PosDef)
    (hC : (A.val * B * A.val.transpose).PosDef) :
    pointOfPositiveMatrix (A.val * B * A.val.transpose) hC = A • pointOfPositiveMatrix B hB := by
  apply hyperbolicShape_injective
  rw [hyperbolicShape_smul,hyperbolicShape_pointOfPositiveMatrix,hyperbolicShape_pointOfPositiveMatrix]
  have hDet : (A.val * B * A.val.transpose).det = B.det := by
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,A.property,one_mul,mul_one]
  rw [hDet,Matrix.mul_smul,Matrix.smul_mul]

#print axioms hyperbolicShape_smul
#print axioms pointOfPositiveMatrix_conjugate

end WP.V5.Stage1.MarkedPantsFamilyProposal
