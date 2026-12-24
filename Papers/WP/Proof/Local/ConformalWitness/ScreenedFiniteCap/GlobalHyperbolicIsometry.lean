import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.BallMetricRigidity
import Papers.WP.Proof.Geometry.FiniteTriangleSLNormalization
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure

/-! A full metric isometry of the original hyperbolic plane preserves
its original Poincaré area, including in the reflecting case. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.Geometry.HyperbolicGaussBonnet

private def verticalPoint (t : ℝ) : ℍ := ⟨⟨0, Real.exp t⟩, Real.exp_pos _⟩

private def inversionMatrix : SL(2, ℝ) := ⟨!![0, -1; 1, 0], by norm_num⟩

private theorem inversionMatrix_vertical (z : ℍ) (hz : z.re = 0) :
    (inversionMatrix • z).re = 0 ∧
      Real.log (inversionMatrix • z).im = -Real.log z.im := by
  have he : ((inversionMatrix • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [inversionMatrix, div_eq_mul_inv]
  have hRe : (inversionMatrix • z).re = 0 := by
    change ((inversionMatrix • z : ℍ) : ℂ).re = _
    rw [he, Complex.neg_re, Complex.inv_re, UpperHalfPlane.coe_re, hz, zero_div, neg_zero]
  have hIm : (inversionMatrix • z).im = z.im⁻¹ := by
    change ((inversionMatrix • z : ℍ) : ℂ).im = _
    rw [he, Complex.neg_im, Complex.inv_im, neg_div, neg_neg, Complex.normSq_apply,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hz, zero_mul, zero_add]
    field_simp [z.im_ne_zero]
  exact ⟨hRe, by rw [hIm, Real.log_inv]⟩

theorem frame_smul_vertical_center (z w : ℍ) (hz : z.re = 0) :
    ((z.toSL2R • w : ℍ) : ℂ) = (z.im : ℂ) * w := by
  have h0 : (Real.sqrt z.im : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr z.im_pos).ne'
  have hsq : (Real.sqrt z.im : ℂ) * (Real.sqrt z.im : ℂ) = (z.im : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt z.im_pos.le
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self_apply, UpperHalfPlane.coe_toSL2R, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hz, zero_div,
    Complex.ofReal_zero, add_zero, zero_mul, zero_add, one_div, Complex.ofReal_inv]
  field_simp [h0]
  linear_combination (w : ℂ) * hsq

/-- Every isometry of the actual upper half plane is an SL action
possibly preceded by its original vertical reflection. -/
theorem hyperbolic_isometry_eq_SL_or_reflection (f : ℍ → ℍ) (hf : Isometry f) :
    ∃ A : SL(2, ℝ), (∀ z, f z = A • z) ∨ (∀ z, f z = A • (UpperHalfPlane.J • z)) := by
  let o : ℍ := UpperHalfPlane.I
  let v := verticalPoint 1
  have hv : v.re = 0 := rfl
  have hvLog : Real.log v.im = 1 := Real.log_exp 1
  have ho : o.re = 0 := UpperHalfPlane.I_re
  have hoLog : Real.log o.im = 0 := by simp [o]
  have hDist : dist v o = 1 := by
    rw [UpperHalfPlane.dist_of_re_eq (hv.trans ho.symm), Real.dist_eq, hvLog, hoLog]
    norm_num
  have hvo : v ≠ o := by
    intro he
    rw [he, dist_self] at hDist
    norm_num at hDist
  obtain ⟨M, hMo, hMv⟩ := canonical_exists_pair_vertical (f o) (f v)
  have hD : |Real.log (M • f v).im - Real.log (M • f o).im| = 1 := by
    rw [← Real.dist_eq, ← UpperHalfPlane.dist_of_re_eq (hMv.trans hMo.symm),
      (isometry_smul ℍ M).dist_eq, hf.dist_eq, hDist]
  have hUp : ∃ P : SL(2, ℝ), (P • f o).re = 0 ∧ (P • f v).re = 0 ∧
      Real.log (P • f v).im - Real.log (P • f o).im = 1 := by
    by_cases hs : 0 ≤ Real.log (M • f v).im - Real.log (M • f o).im
    · exact ⟨M, hMo, hMv, (abs_of_nonneg hs).symm.trans hD⟩
    · rw [abs_of_neg (lt_of_not_ge hs)] at hD
      refine ⟨inversionMatrix * M, ?_, ?_, ?_⟩
      · rw [mul_smul]
        exact (inversionMatrix_vertical _ hMo).1
      · rw [mul_smul]
        exact (inversionMatrix_vertical _ hMv).1
      · rw [mul_smul, mul_smul, (inversionMatrix_vertical _ hMv).2,
          (inversionMatrix_vertical _ hMo).2]
        linarith only [hD]
  obtain ⟨P, hPo, hPv, hL⟩ := hUp
  let p := P • f o
  let q := P • f v
  let Q := p.toSL2R
  have hQo : Q • o = p := UpperHalfPlane.toSL2R_smul_I p
  have hQv : Q • v = q := by
    apply UpperHalfPlane.coe_injective
    change ((p.toSL2R • v : ℍ) : ℂ) = (q : ℂ)
    rw [frame_smul_vertical_center p v hPo]
    apply Complex.ext
    · have hq : q.re = 0 := hPv
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        UpperHalfPlane.coe_re, hv, hq, mul_zero, zero_mul, sub_zero]
    · have hl : Real.log q.im = Real.log p.im + 1 := by
        change Real.log q.im - Real.log p.im = 1 at hL
        linarith only [hL]
      have him : q.im = p.im * Real.exp 1 := by
        rw [← Real.exp_log q.im_pos, hl, Real.exp_add, Real.exp_log p.im_pos]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, add_zero]
      exact him.symm
  let T := Q⁻¹ * P
  let g (z : ℍ) := T • f z
  have hg : Isometry g := (isometry_smul ℍ T).comp hf
  have hgo : g o = o := by
    change (Q⁻¹ * P) • f o = o
    rw [mul_smul]
    change Q⁻¹ • p = o
    rw [← hQo, inv_smul_smul]
  have hgv : g v = v := by
    change (Q⁻¹ * P) • f v = v
    rw [mul_smul]
    change Q⁻¹ • q = v
    rw [← hQv, inv_smul_smul]
  have hRecover (z : ℍ) : f z = T⁻¹ • g z := (inv_smul_smul T (f z)).symm
  rcases hyperbolic_isometry_fixing_vertical_pair g hg hgo v hv hvo hgv with h | h
  · exact ⟨T⁻¹, Or.inl fun z => by rw [hRecover z, h z]⟩
  · exact ⟨T⁻¹, Or.inr fun z => by rw [hRecover z, h z]⟩

/-- The complete hyperbolic isometry group acts through the original
general linear action, proved from metric preservation. -/
theorem hyperbolic_isometry_eq_GL_smul (f : ℍ → ℍ) (hf : Isometry f) :
    ∃ A : GL (Fin 2) ℝ, ∀ z, f z = A • z := by
  obtain ⟨P, h | h⟩ := hyperbolic_isometry_eq_SL_or_reflection f hf
  · exact ⟨Matrix.SpecialLinearGroup.mapGL ℝ P, h⟩
  · exact ⟨Matrix.SpecialLinearGroup.mapGL ℝ P * UpperHalfPlane.J, fun z => by
      rw [mul_smul]
      exact h z⟩

/-- Measured pointed-ball lifting keeps exactly the original Poincaré
volume upstairs even when its lift reverses orientation. -/
theorem hyperbolic_isometry_measurePreserving (f : ℍ → ℍ) (hf : Isometry f) :
    MeasurePreserving f volume volume := by
  obtain ⟨A, hA⟩ := hyperbolic_isometry_eq_GL_smul f hf
  have he : f = fun z : ℍ => A • z := funext hA
  rw [he]
  exact measurePreserving_smul A volume

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
