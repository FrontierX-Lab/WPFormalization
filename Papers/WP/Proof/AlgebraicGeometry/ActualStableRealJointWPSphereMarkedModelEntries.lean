import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafMarkedCurrent

/-! A polynomial estimate for the moving half-frame in the actual cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped UpperHalfPlane MatrixGroups Matrix.Norms.Elementwise
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Reflection

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

open UpperHalfPlane

theorem entry_estimate (P : SL₂) (z : ℂ) (i : Fin 2) :
    ‖(P.val i 0 : ℂ) * z + P.val i 1‖ ≤ ‖P.val‖ * (1 + ‖z‖) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Complex.norm_real,mul_add,mul_one,add_comm]
  exact add_le_add (Matrix.norm_entry_le_entrywise_sup_norm P.val)
    (mul_le_mul_of_nonneg_right (Matrix.norm_entry_le_entrywise_sup_norm P.val)
      (norm_nonneg _))

theorem triangular_estimate (P : SL₂) (z : ℍ) (hz : 1 ≤ z.im) :
    ‖triangular (P • z).re (Real.sqrt (P • z).im)‖ ≤ ‖P.val‖ * (1 + ‖(z : ℂ)‖) := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ P
  let w := G • z
  let s := Real.sqrt w.im
  let u := ‖num G z‖
  let d := ‖denom G z‖
  let b := ‖P.val‖ * (1 + ‖(z : ℂ)‖)
  have hd : 0 < d := norm_pos_iff.mpr (denom_ne_zero G z)
  have hs : 0 < s := Real.sqrt_pos.mpr w.im_pos
  have hs' : s ^ 2 = w.im := Real.sq_sqrt w.im_pos.le
  have hn : w.im = z.im / d ^ 2 := by
    simp only [w,im_smul_eq_div_normSq,Complex.normSq_eq_norm_sq]
    simp [G,d]
  have h₁ : (s * d) ^ 2 = z.im := by
    rw [mul_pow,hs',hn,div_mul_cancel₀ _ (by positivity)]
  have h₂ : 1 ≤ s * d := by nlinarith [mul_pos hs hd]
  have h₃ : s⁻¹ ≤ d := by
    rw [← one_div,div_le_iff₀ hs,mul_comm]
    exact h₂
  have hd' : d ≤ b := entry_estimate P z 1
  have hu' : u ≤ b := entry_estimate P z 0
  have hw : ‖(w : ℂ)‖ * d = u := by
    unfold w
    rw [coe_smul_of_det_pos (by simp [G]),norm_div]
    exact div_mul_cancel₀ _ hd.ne'
  have h₄ : ‖(w : ℂ)‖ / s ≤ b := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _)).trans (hw.le.trans hu')
  have h₅ : ‖s‖ ≤ b := by
    rw [Real.norm_of_nonneg hs.le]
    refine le_trans ((le_div_iff₀ hs).mpr ?_) h₄
    rw [← sq,hs']
    exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have h₆ : ‖-w.re / s‖ ≤ b := by
    rw [norm_div,norm_neg,Real.norm_of_nonneg hs.le,Real.norm_eq_abs]
    exact (div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hs.le).trans h₄
  have h₇ : ‖s⁻¹‖ ≤ b := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact h₃.trans hd'
  have hb : 0 ≤ b := hd.le.trans hd'
  change ‖triangular w.re s‖ ≤ b
  apply (Matrix.norm_le_iff hb).mpr
  intro i j
  fin_cases i <;> fin_cases j
  · exact h₅
  · exact h₆
  · exact (norm_zero (E := ℝ)).le.trans hb
  · exact h₇

end Physical.Holonomy.Goldman.Periods.Reflection
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
