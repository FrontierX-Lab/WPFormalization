import Papers.WP.Proof.RandomGeometry.V5BCNative.SideDevelopment.Matrices

/-! The formulas below use the original sidePoint parametrizations, including
the oriented semicircle on side zero. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.SideDevelopment
open WP.V5.Local WP.V5.Brownian.BC.Geometry

theorem sideFrame_smul (j : Fin 3) (t : ℝ) :
    sideFrame j • sidePoint 2 t = sidePoint j t := by
  have he : Real.exp (2*t) = Real.exp t ^ 2 := by
    rw [two_mul,Real.exp_add,pow_two]
  have hm : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
  have ht : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  apply UpperHalfPlane.ext
  fin_cases j <;>
    simp only [sideFrame,WP.V5.Local.Representation.mk_smul,
      UpperHalfPlane.coe_specialLinearGroup_apply]
  · apply Complex.ext <;>
      norm_num [sideFrameSL,sidePoint,Complex.div_re,Complex.div_im,
        Complex.normSq_apply,he,hm]
    all_goals field_simp [ht]
    all_goals ring
  · apply Complex.ext <;>
      norm_num [sideFrameSL,sidePoint,Complex.div_re,Complex.div_im,
        Complex.normSq_apply,he,hm]
    all_goals field_simp [ht]
  · simp [sideFrameSL]

theorem reversal_smul (c t : ℝ) :
    reversal c • sidePoint 2 t = sidePoint 2 (c-t) := by
  have he : Real.exp (c-t) = Real.exp c / Real.exp t := Real.exp_sub c t
  have h1 : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
  have h2 : Real.exp (-c/2) = (Real.exp (c/2))⁻¹ := by
    rw [neg_div,Real.exp_neg]
  have h3 : Real.exp c = Real.exp (c/2)^2 := by
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  have ht : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  have hc : Real.exp (c/2) ≠ 0 := (Real.exp_pos (c/2)).ne'
  have h4 : Real.exp (t-c) = Real.exp t / Real.exp (c/2)^2 := by
    rw [Real.exp_sub,h3]
  apply UpperHalfPlane.ext
  simp only [reversal,WP.V5.Local.Representation.mk_smul,
    UpperHalfPlane.coe_specialLinearGroup_apply]
  apply Complex.ext <;>
    norm_num [reversalSL,sidePoint,Complex.div_re,Complex.div_im,
      Complex.normSq_apply,Real.exp_neg,he,h1,h2,h3]
  all_goals
    have hC : Complex.exp ((c:ℂ)/2) = (Real.exp (c/2):ℂ) := by
      rw [show (c:ℂ)/2 = ((c/2:ℝ):ℂ) by push_cast; rfl, ←Complex.ofReal_exp]
    simp only [hC,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,zero_div,neg_zero,add_zero,zero_add]
  · rw [h4]
    field_simp [ht,hc]
    ring

end WP.V5.Brownian.BC.SideDevelopment
