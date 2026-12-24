import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowModel
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadePeriodCylinder
import Papers.WP.Proof.Geometry.BasedDisplacement

/-! A uniform estimate for the axial trace, independent of the developing frame. -/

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

theorem waist_frame_point (z : ℍ) (θ : ℝ) :
    mirrorSL (halfFrame (z : ℂ) θ) • UpperHalfPlane.I = z := by
  let B := mirrorSL (halfFrame (z : ℂ) θ)
  let s := Real.sqrt z.im
  have hs : 0 < s := Real.sqrt_pos.mpr z.im_pos
  have hB : B.val =
      !![s * Real.cos θ + -z.re / s * Real.sin θ,
        -(s * -Real.sin θ + -z.re / s * Real.cos θ);
        -(s⁻¹ * Real.sin θ), s⁻¹ * Real.cos θ] := by
    change mirror (halfFrame (z : ℂ) θ).val = _
    rw [mirror_entries,halfFrame_matrix θ z.im_pos,model]
    simp [Matrix.mul_apply,Fin.sum_univ_two,triangular,turn,s]
  have hd : (B 1 0) ^ 2 + (B 1 1) ^ 2 = (s ^ 2)⁻¹ := by
    rw [hB]
    simp only [Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.of_apply,neg_sq,
      mul_pow,inv_pow,← mul_add,Real.sin_sq_add_cos_sq,mul_one]
  have hn : B 0 0 * B 1 0 + B 0 1 * B 1 1 = z.re * (s ^ 2)⁻¹ := by
    rw [hB]
    simp only [Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.of_apply]
    field_simp
    linear_combination z.re * Real.sin_sq_add_cos_sq θ
  obtain ⟨hr, hi⟩ := smul_I_coordinates B
  rw [hn,hd,mul_div_cancel_right₀ _ (by positivity)] at hr
  rw [hd,one_div,inv_inv,Real.sq_sqrt z.im_pos.le] at hi
  exact UpperHalfPlane.ext (Complex.ext hr hi)

theorem waist_frame_bound (B : SL₂) (hi : (B • UpperHalfPlane.I).im = 1)
    (hr : |(B • UpperHalfPlane.I).re| ≤ 1) : ‖B.val‖ ≤ 2 := by
  obtain ⟨hx, hy⟩ := smul_I_coordinates B
  rw [hi,one_div,eq_comm,inv_eq_one] at hy
  rw [hx,hy,div_one] at hr
  have hd := B.property
  rw [Matrix.det_fin_two] at hd
  have he : (B 0 0)^2 + (B 0 1)^2 ≤ 2 := by
    calc
      _ = ((B 0 0)^2 + (B 0 1)^2) * ((B 1 0)^2 + (B 1 1)^2) := by rw [hy,mul_one]
      _ = (B 0 0 * B 1 0 + B 0 1 * B 1 1)^2 +
          (B 0 0 * B 1 1 - B 0 1 * B 1 0)^2 := by ring
      _ ≤ 2 := by
        rw [hd,← sq_abs]
        nlinarith [abs_nonneg (B 0 0 * B 1 0 + B 0 1 * B 1 1)]
  apply (Matrix.norm_le_iff zero_le_two).mpr
  intro i j
  rw [Real.norm_eq_abs,abs_le]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one] <;>
    constructor <;> nlinarith [sq_nonneg (B 0 0),sq_nonneg (B 0 1),
      sq_nonneg (B 1 0),sq_nonneg (B 1 1)]

theorem waist_trace_norm (X : Mat) : ‖trace unit X‖ ≤ 2 * ‖X‖ := by
  have he : trace unit X = X 0 0 - X 1 1 := by
    simp [trace, unit, Matrix.trace_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  rw [he,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (Matrix.norm_entry_le_entrywise_sup_norm X) (Matrix.norm_entry_le_entrywise_sup_norm X))

theorem waist_trace_frame (A : SL₂) (z : ℍ) (hi : z.im = 1) (hr : |z.re| ≤ 1)
    (r θ : ℝ) (X : Mat) :
    ‖trace (generator A) (mirror (act
      (proj (halfFrame (↑(A • Axial.diagonal r • z) : ℂ) θ)) X))‖ ≤ 32 * ‖X‖ := by
  let P := A * Axial.diagonal r
  let H := halfFrame (↑(A • Axial.diagonal r • z) : ℂ) θ
  let B := P⁻¹ * mirrorSL H
  have hb : B • UpperHalfPlane.I = z := by
    rw [show B = P⁻¹ * mirrorSL (halfFrame (↑(P • z) : ℂ) θ) by simp only [B,H,P,mul_smul],
      mul_smul,waist_frame_point,inv_smul_smul]
  have hn := waist_frame_bound B (by rwa [hb]) (by rwa [hb])
  have ha : generator A = act (proj P) unit := by
    rw [show P = A * Axial.diagonal r from rfl,map_mul,act_mul,unit_fix,generator]
  have he : mirror (act (proj H) X) = act (proj P) (act (proj B) (mirror X)) := by
    rw [← act_mul,← map_mul,show P * B = mirrorSL H from mul_inv_cancel_left _ _,
      mirror_proj,mirror_act]
  rw [ha,he,trace_act]
  refine (waist_trace_norm _).trans ?_
  have h : ‖act (proj B) (mirror X)‖ ≤ 16 * ‖X‖ := by
    rw [act_proj]
    refine (product_estimate _ _).trans ?_
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left ((product_estimate _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hn zero_le_two) (mirror_estimate X)
        (norm_nonneg _) (by norm_num))) zero_le_two)
      ((inverse_estimate B).trans hn) (norm_nonneg _) (by positivity)) (le_of_eq ?_)
    ring
  exact (mul_le_mul_of_nonneg_left h zero_le_two).trans_eq (by ring)

end Physical.Holonomy.Goldman.Periods.Reflection
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
