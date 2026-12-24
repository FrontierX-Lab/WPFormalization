import Papers.WP.Proof.Spectral.Huang.ModelCauchy.SourceObjects

/-! The original F is genuinely ENTIRE, from the actual smooth compact
bump. No holomorphy or strip-decay field is added to the source. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.FiniteCauchy
open MeasureTheory Set Complex Filter Metric CriticalCountProof ShiftedFourier ModelZeta ZetaSplit
open scoped _root_.Topology

lemma source_multiplier_laplace (b : HuangBump) (z : ℂ) :
    sourceMultiplierF b z = ∫ u : ℝ, (huangBumpConvolution b u : ℂ)*
      Complex.exp ((z-1/2)*(u : ℂ)) := by
  unfold sourceMultiplierF bumpTransform unscaledTransform
  congr 1
  funext u
  congr 1
  congr 1
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem source_multiplier_entire (b : HuangBump) :
    AnalyticOnNhd ℂ (sourceMultiplierF b) univ := by
  have he : sourceMultiplierF b = fun z : ℂ => ∫ u : ℝ,
      (huangBumpConvolution b u : ℂ)*Complex.exp ((z-1/2)*(u : ℂ)) := funext (source_multiplier_laplace b)
  rw [he]
  apply analytic_integral_of_local_majorant volume _ univ isOpen_univ
  · intro z
    have hc : Continuous (fun u : ℝ => (huangBumpConvolution b u : ℂ)*
        Complex.exp ((z-1/2)*(u : ℂ))) :=
      (Complex.continuous_ofReal.comp (bump_convolution_continuous b)).mul (by fun_prop)
    exact hc.aestronglyMeasurable
  · intro u
    have hlin : AnalyticOnNhd ℂ (fun z : ℂ => (z-1/2)*(u : ℂ)) univ :=
      (analyticOnNhd_id.sub analyticOnNhd_const).mul analyticOnNhd_const
    exact analyticOnNhd_const.mul hlin.cexp
  · intro z _hz
    let H : ℝ → ℝ := fun u => |huangBumpConvolution b u| *Real.exp ((‖z‖+3)*|u|)
    have hH : Integrable H :=
      ((bump_convolution_continuous b).abs.mul (by fun_prop)).integrable_of_hasCompactSupport
        (bump_convolution_compact b).abs.mul_right
    refine ⟨1, by norm_num, subset_univ _, H, hH, ?_⟩
    filter_upwards [] with u
    intro w hw
    have hw' : ‖w-z‖ ≤ 2 := by simpa only [mem_closedBall, dist_eq_norm, mul_one] using hw
    have hn := norm_add_le (w-z) z
    rw [sub_add_cancel] at hn
    have hnw : ‖w‖ ≤ ‖z‖+2 := by linarith
    have hsub : ‖w-1/2‖ ≤ ‖z‖+3 := by
      have hh := norm_sub_le w (1/2 : ℂ)
      norm_num at hh
      linarith
    have hpow : ((w-1/2)*(u : ℂ)).re ≤ (‖z‖+3)*|u| := by
      calc
        _ ≤ ‖(w-1/2)*(u : ℂ)‖ := Complex.re_le_norm _
        _ = ‖w-1/2‖*|u| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ _ := mul_le_mul_of_nonneg_right hsub (abs_nonneg u)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpow) (abs_nonneg _)

end WP.V5.Spectral.FiniteCauchy
