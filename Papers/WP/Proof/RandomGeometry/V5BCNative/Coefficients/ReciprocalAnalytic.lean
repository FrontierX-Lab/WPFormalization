import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.MinusSecondBounds
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.CriticalDictionary

/-! Actual radius, characteristic equation and derivative signs needed for
ordinary singular inversion. The disk is obtained by a factorial majorant,
strictly beyond the actual critical point. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open WP WP.Analysis Set Filter
open scoped Topology

def reciprocalRadius : ℝ := (3/2)/Real.pi^2

def besselReciprocal (z:ℂ) : ℂ :=
  (-iteratedDeriv 2 X ((Real.pi:ℂ)^2*z))⁻¹

lemma reciprocalRadius_pos : 0<reciprocalRadius := by
  unfold reciprocalRadius
  positivity

lemma criticalZ_lt_reciprocalRadius : WP.V5.BC.criticalZ<reciprocalRadius := by
  exact (div_lt_div_iff_of_pos_right (sq_pos_of_pos Real.pi_pos)).mpr y₀_lt_three_halves

lemma besselReciprocal_denominator_ne_zero (z:ℂ) (hz:z∈Metric.ball 0 reciprocalRadius) :
    -iteratedDeriv 2 X ((Real.pi:ℂ)^2*z)≠0 := by
  apply minusSecond_ne_zero_closed_disk
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  rw [Metric.mem_ball,dist_zero_right] at hz
  change ‖z‖<(3/2)/Real.pi^2 at hz
  have h := (lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mp hz
  nlinarith

lemma besselReciprocal_analytic :
    AnalyticOnNhd ℂ besselReciprocal (Metric.ball 0 reciprocalRadius) := by
  intro z hz
  unfold besselReciprocal
  exact ((((iteratedDeriv_X_differentiable 2).analyticAt _).comp
    (analyticAt_const.mul analyticAt_id)).neg).inv
      (besselReciprocal_denominator_ne_zero z hz)

lemma scaledInverseMap_mul_reciprocal (z:ℂ) (hz:z∈Metric.ball 0 reciprocalRadius) :
    scaledInverseMap z*besselReciprocal z=z := by
  rw [←markedEntire_pi_eq_inverseMap,markedEntire,besselReciprocal]
  have hn:=besselReciprocal_denominator_ne_zero z hz
  have he : -z*iteratedDeriv 2 X ((Real.pi:ℂ)^2*z)=
      z*(-iteratedDeriv 2 X ((Real.pi:ℂ)^2*z)) := by ring
  rw [he,mul_assoc,mul_inv_cancel₀ hn,mul_one]

lemma besselReciprocal_zero : besselReciprocal 0=1 := by
  have he : iteratedDeriv 2 X (0:ℂ)= -1 := by simpa using iteratedDeriv_X_succ_zero 1
  simp only [besselReciprocal,mul_zero,he,neg_neg,inv_one]

lemma besselReciprocal_critical_mem :
    (WP.V5.BC.criticalZ:ℂ)∈Metric.ball 0 reciprocalRadius := by
  rw [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos WP.V5.BC.criticalZ_pos]
  exact criticalZ_lt_reciprocalRadius

lemma besselReciprocal_critical :
    besselReciprocal (WP.V5.BC.criticalZ:ℂ)=
      (WP.V5.BC.criticalZ/WP.V5.BC.criticalXi:ℝ) := by
  have he:=scaledInverseMap_mul_reciprocal _ besselReciprocal_critical_mem
  rw [scaledInverseMap_critical] at he
  push_cast
  apply (eq_div_iff (by exact_mod_cast WP.V5.BC.criticalXi_pos.ne' :
    (WP.V5.BC.criticalXi:ℂ)≠0)).mpr
  exact (mul_comm _ _).trans he

lemma scaledInverseMap_reciprocal_critical_event :
    (fun z=>scaledInverseMap z*besselReciprocal z)=ᶠ[𝓝 (WP.V5.BC.criticalZ:ℂ)]
      (fun z:ℂ=>z) := by
  filter_upwards [Metric.isOpen_ball.mem_nhds besselReciprocal_critical_mem] with z hz
  exact scaledInverseMap_mul_reciprocal z hz

lemma besselReciprocal_characteristic :
    besselReciprocal (WP.V5.BC.criticalZ:ℂ)=
      (WP.V5.BC.criticalZ:ℂ)*deriv besselReciprocal (WP.V5.BC.criticalZ:ℂ) := by
  have ha := besselReciprocal_analytic _ besselReciprocal_critical_mem
  have hd := (((scaledInverseMap_entire _).hasDerivAt).mul ha.differentiableAt.hasDerivAt).deriv
  change deriv (fun z=>scaledInverseMap z*besselReciprocal z) _=
    deriv scaledInverseMap _*besselReciprocal _+
      scaledInverseMap _*deriv besselReciprocal _ at hd
  have he:=scaledInverseMap_reciprocal_critical_event.deriv_eq
  rw [deriv_id''] at he
  change deriv (fun z=>scaledInverseMap z*besselReciprocal z) _=1 at he
  rw [hd,scaledInverseMap_critical_deriv,zero_mul,zero_add,
    scaledInverseMap_critical] at he
  rw [besselReciprocal_critical]
  have hξ:(WP.V5.BC.criticalXi:ℂ)≠0 := by exact_mod_cast WP.V5.BC.criticalXi_pos.ne'
  push_cast
  symm
  apply (eq_div_iff hξ).mpr
  linear_combination (WP.V5.BC.criticalZ:ℂ)*he

lemma besselReciprocal_critical_positive :
    0<(besselReciprocal (WP.V5.BC.criticalZ:ℂ)).re := by
  rw [besselReciprocal_critical,Complex.ofReal_re]
  exact div_pos WP.V5.BC.criticalZ_pos WP.V5.BC.criticalXi_pos

lemma besselReciprocal_critical_second_positive :
    0<(iteratedDeriv 2 besselReciprocal (WP.V5.BC.criticalZ:ℂ)).re := by
  have ha := besselReciprocal_analytic _ besselReciprocal_critical_mem
  have he := scaledInverseMap_reciprocal_critical_event.iteratedDeriv_eq 2
  rw [iteratedDeriv_fun_mul (scaledInverseMap_entire.analyticAt _).contDiffAt ha.contDiffAt] at he
  norm_num [Finset.sum_range_succ,iteratedDeriv_zero,iteratedDeriv_one,
    scaledInverseMap_critical_deriv,scaledInverseMap_critical,iteratedDeriv_fun_id] at he
  have hre:=congrArg Complex.re he
  rw [besselReciprocal_critical] at hre
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_mul,sub_zero,Complex.zero_re] at hre
  have hnegative : (iteratedDeriv 2 scaledInverseMap (WP.V5.BC.criticalZ:ℂ)).re*
      (WP.V5.BC.criticalZ/WP.V5.BC.criticalXi)<0 :=
    mul_neg_of_neg_of_pos scaledInverseMap_critical_second_neg
      (div_pos WP.V5.BC.criticalZ_pos WP.V5.BC.criticalXi_pos)
  nlinarith [WP.V5.BC.criticalXi_pos]

end WP.V5.Brownian.BC.CoefficientRoot
