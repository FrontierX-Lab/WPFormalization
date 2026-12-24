import Papers.WP.Proof.Spectral.Funnel.PingPong.ParabolicComplexAction

/-! Genuine ping-pong inequalities on ℍ for the literal source generators.
The complex norm is used only to define the two actual domains; no geometric
word length, free-group identity or discreteness is assumed. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelWordProof
open scoped UpperHalfPlane MatrixGroups

lemma nonzero_integer_norm_parameter (w : ℝ) (m : ℤ) (hw : 0 ≤ w) (hm : m ≠ 0) :
    w ≤ |(m:ℝ)*w| := by
  have hm1 : (1:ℝ) ≤ |(m:ℝ)| := by
    exact_mod_cast Int.one_le_abs hm
  rw [abs_mul,abs_of_nonneg hw]
  nlinarith

lemma parabolicA_norm_lower (t : ℝ) (z : ℍ) :
    |t|-‖(z:ℂ)‖ ≤ ‖((parabolicA t • z : ℍ):ℂ)‖ := by
  rw [parabolicA_coe_smul]
  have h:=norm_sub_norm_le (t:ℂ) (-(z:ℂ))
  simpa only [Complex.norm_real,Real.norm_eq_abs,norm_neg,sub_neg_eq_add,add_comm] using h

lemma parabolicB_coe_smul_inv (t : ℝ) (z : ℍ) :
    ((parabolicB t • z : ℍ):ℂ)=((z:ℂ)⁻¹-(t:ℂ))⁻¹ := by
  rw [parabolicB_coe_smul]
  have hz : (z:ℂ) ≠ 0 := by
    intro h
    have hi:=z.im_pos
    change 0 < (z:ℂ).im at hi
    rw [h] at hi
    simp at hi
  have he : (z:ℂ)⁻¹-(t:ℂ)=(1-(t:ℂ)*(z:ℂ))/(z:ℂ) := by
    field_simp
  rw [he,inv_div]

/-- Every nonzero A-power sends the closed unit disk beyond radius w−1. -/
theorem parabolicA_power_norm_outer (w : ℝ) (hw : 2 < w) (m : ℤ) (hm : m ≠ 0)
    (z : ℍ) (hz : ‖(z:ℂ)‖ ≤ 1) :
    w-1 ≤ ‖((parabolicA w^m • z : ℍ):ℂ)‖ := by
  rw [parabolicA_zpow]
  have ht:=nonzero_integer_norm_parameter w m (by linarith) hm
  have h:=parabolicA_norm_lower ((m:ℝ)*w) z
  linarith

/-- Every nonzero B-power sends the exterior into radius (w−1)⁻¹. -/
theorem parabolicB_power_norm_inner (w : ℝ) (hw : 2 < w) (m : ℤ) (hm : m ≠ 0)
    (z : ℍ) (hz : 1 ≤ ‖(z:ℂ)‖) :
    ‖((parabolicB w^m • z : ℍ):ℂ)‖ ≤ (w-1)⁻¹ := by
  rw [parabolicB_zpow,parabolicB_coe_smul_inv,norm_inv]
  have ht:=nonzero_integer_norm_parameter w m (by linarith) hm
  have hzi : ‖(z:ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hz
  have hd:=norm_sub_norm_le (((m:ℝ)*w:ℝ):ℂ) ((z:ℂ)⁻¹)
  rw [Complex.norm_real,Real.norm_eq_abs,norm_sub_rev] at hd
  have hd' : w-1 ≤ ‖(z:ℂ)⁻¹-(((m:ℝ)*w:ℝ):ℂ)‖ := by linarith
  exact inv_anti₀ (by linarith : 0 < w-1) hd'

end WP.V5.Spectral.FunnelPingPongProof
