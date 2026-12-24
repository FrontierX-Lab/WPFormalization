import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistFrame

/-! Reading the axial component of an infinitesimal deformation in the normalized tangent frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Reflection

open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel
open Physical.Liouville WP.V5.Local.Representation
local notation "SL₂" => SL(2, ℝ)

open scoped ComplexConjugate

local notation "i₀" => UpperHalfPlane.I

def axisDenom (B : SL₂) : ℂ := B 1 0 * Complex.I + B 1 1

theorem axis_fixed {B : SL₂} (hb : B • i₀ = i₀) :
    B 0 0 = B 1 1 ∧ B 0 1 = -B 1 0 := by
  have he : (B 0 0 : ℂ) * Complex.I + B 0 1 =
      Complex.I * ((B 1 0 : ℂ) * Complex.I + B 1 1) := by
    have hd : 0 < (B : GL (Fin 2) ℝ).det.val := by simp
    have h := UpperHalfPlane.coe_smul_of_det_pos hd i₀
    change (↑(B • i₀) : ℂ) = _ at h
    rw [hb] at h
    exact (div_eq_iff (UpperHalfPlane.denom_ne_zero (B : GL (Fin 2) ℝ) i₀)).mp h.symm
  exact ⟨by simpa using congrArg Complex.im he, by simpa using congrArg Complex.re he⟩

theorem axis_denom_mul (P : SL₂) {B : SL₂} (hb : B • i₀ = i₀) :
    axisDenom (P * B) = axisDenom P * axisDenom B := by
  obtain ⟨ha,hd⟩ := axis_fixed hb
  apply Complex.ext <;> simp [axisDenom,Matrix.mul_apply,Fin.sum_univ_two,ha,hd] <;> ring

theorem axis_fixed_trace {B : SL₂} (hb : B • i₀ = i₀) (b : ℂ) :
    trace unit (act (proj B) (mirror (sl b 0))) =
      2 * ((axisDenom B)^2 * conj b).re := by
  obtain ⟨ha,hd⟩ := axis_fixed hb
  rw [act_proj,mirror_entries,Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
  simp [trace, unit, Matrix.trace_fin_two, Matrix.vecMul, dotProduct,
    Matrix.mul_apply, sl, Fin.sum_univ_two,
    axisDenom, ha, hd, sq]
  ring

theorem axis_denom_frame (z : ℍ) (θ : ℝ) :
    axisDenom (mirrorSL (halfFrame (z : ℂ) θ)) ^ 2 = phase θ / (z.im : ℂ) := by
  have hm : axisDenom (mirrorSL (halfFrame (z : ℂ) θ)) =
      (Real.cos θ - Complex.I * Real.sin θ) / (Real.sqrt z.im : ℂ) := by
    unfold axisDenom
    change (↑(mirror (halfFrame (z : ℂ) θ).val 1 0) : ℂ) * _ +
      ↑(mirror (halfFrame (z : ℂ) θ).val 1 1) = _
    rw [mirror_entries,halfFrame_matrix θ z.im_pos,model]
    simp [Matrix.mul_apply,Fin.sum_univ_two,triangular,turn,div_eq_mul_inv]
    ring
  rw [hm,div_pow,← Complex.ofReal_pow,Real.sq_sqrt z.im_pos.le,phase]

theorem axis_denom_ne (B : SL₂) : axisDenom B ≠ 0 :=
  UpperHalfPlane.denom_ne_zero (B : GL (Fin 2) ℝ) i₀

theorem axis_phase {P : SL₂} {l w : ℂ} (hw : Complex.exp l * w =
    (axisDenom P ^ 2)⁻¹ * Complex.I) :
    phase (branchAngle l 0) / (axisDenom P ^ 2) = (Real.exp l.re : ℂ) * w := by
  have he := phase_scale l 0
  rw [Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one] at he
  rw [← he,mul_assoc,mul_assoc,hw]
  rw [mul_left_comm (-Complex.I),neg_mul,Complex.I_mul_I,neg_neg,mul_one,div_eq_mul_inv]

theorem axis_frame_trace (P : SL₂) (l w b c : ℂ)
    (hw : Complex.exp l * w = (axisDenom P ^ 2)⁻¹ * Complex.I) :
    let z := P • i₀
    let t := chartDensity l z.im
    trace (generator P) (mirror (act
      (proj (halfFrame (z : ℂ) (branchAngle l 0))) (Physical.Liouville.beta t b (w * c)))) =
      2 * (conj (↑(Real.exp t) * b) * w ^ 2 * c).re := by
  intro z t
  let H := halfFrame (z : ℂ) (branchAngle l 0)
  let B := P⁻¹ * mirrorSL H
  have hb : B • i₀ = i₀ := by
    rw [show B = P⁻¹ * mirrorSL (halfFrame (z : ℂ) (branchAngle l 0)) from rfl,
      mul_smul,waist_frame_point,inv_smul_smul]
  have hf : axisDenom B ^ 2 = 2 * (scale t : ℂ) * w := by
    have he := axis_denom_mul P hb
    rw [show P * B = mirrorSL H from mul_inv_cancel_left _ _] at he
    have hh := axis_denom_frame z (branchAngle l 0)
    change axisDenom (mirrorSL H) ^ 2 = _ at hh
    rw [he,mul_pow] at hh
    have ht : scale t = Real.exp l.re / (2 * z.im) := scale_log_frame _ z.im_pos
    have hq : axisDenom B ^ 2 = phase (branchAngle l 0) / (z.im : ℂ) / axisDenom P ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 (axis_denom_ne P)),mul_comm]
      exact hh
    rw [hq,ht,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
    have hp := axis_phase hw
    rw [div_right_comm,hp]
    ring
  have he (X : Mat) : mirror (act (proj H) X) = act (proj P) (act (proj B) (mirror X)) := by
    rw [← act_mul,← map_mul,show P * B = mirrorSL H from mul_inv_cancel_left _ _,
      mirror_proj,mirror_act]
  change trace (generator P) (mirror (act (proj H) (Physical.Liouville.beta t b (w * c)))) = _
  rw [generator,he,trace_act,Physical.Liouville.beta,axis_fixed_trace hb,hf,← scale_sq]
  simp only [map_mul,map_pow,map_ofNat,Complex.conj_ofReal,starRingEnd_self_apply,
    Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_pow]
  congr 2
  ring

end Physical.Holonomy.Goldman.Periods.Reflection
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
