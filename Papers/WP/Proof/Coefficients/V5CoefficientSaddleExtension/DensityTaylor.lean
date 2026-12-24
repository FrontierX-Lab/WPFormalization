import Papers.WP.Proof.Coefficients.V5CoefficientSaddleExtension.ComplexInverse
import Papers.WP.Proof.Coefficients.AdjacentSaddleCalibration
import Papers.WP.Proof.Analysis.ParameterRegular

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.SaddleExtension
open Set Filter Asymptotics WP.Coefficients WP.Analysis
open scoped Topology

lemma actual_mean_analytic_zero : AnalyticAt ℝ unscaledMean 0 := by
  obtain ⟨R,hR,hzero⟩ := unscaled_kernel_zero_free_radius
  have hRp : 0<R := (r_pos 0 ⟨le_rfl,y₀_pos⟩).trans hR
  have ha := kernelComplexMean_analyticAt R (fun w hw => hzero w hw.le) 0 (by simpa using hRp)
  simpa only [kernelComplexMean_re] using ha.re_ofReal

lemma actual_mean_deriv_zero : deriv unscaledMean 0=1/5 := by
  rw [(unscaledMean_hasDerivAt 0 ⟨le_rfl,(r_pos 0 ⟨le_rfl,y₀_pos⟩).le⟩).deriv,Complex.ofReal_zero,kernelComplexMean_deriv_zero]
  norm_num

lemma actual_trigDensity_even (t : ℝ) : trigDensity (-t)=trigDensity t := by
  calc
    _=(-(t^2*Real.sin t))/(-(Real.sin t-t*Real.cos t)) := by
      unfold trigDensity
      simp only [neg_sq,Real.sin_neg,Real.cos_neg]
      congr 1 <;>ring
    _=_ := neg_div_neg_eq _ _

theorem degree_saddle_top_taylor_proof :
    (fun t : ℝ => trigDensity t-(3-t^2/5))=O[𝓝[≠] (0:ℝ)] (fun t => t^4) := by
  have he := analytic_first_order_error_at_zero unscaledMean actual_mean_analytic_zero
  have he' : (fun z : ℝ => unscaledMean z-z/5)=O[𝓝 (0:ℝ)] (fun z => z^2) := by
    simpa only [unscaledMean_zero,actual_mean_deriv_zero,sub_zero,div_eq_mul_inv,one_mul,mul_comm] using he
  have ht : Tendsto (fun t : ℝ => t^2/2) (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)) := by
    have hc : Continuous (fun t : ℝ => t^2/2) := by fun_prop
    have hh : Tendsto (fun t : ℝ => t^2/2) (𝓝 (0:ℝ)) (𝓝 (0:ℝ)) := by
      simpa only [zero_pow (by norm_num : 2≠0),zero_div] using (hc.continuousAt (x:=(0:ℝ))).tendsto
    exact hh.mono_left nhdsWithin_le_nhds
  have hcomp := (he'.comp_tendsto ht).const_mul_left (-2:ℝ)
  have hscale : (fun t : ℝ => (t^2/2)^2)=O[𝓝[≠] (0:ℝ)] (fun t => t^4) := by
    convert isBigO_const_mul_self (1/4:ℝ) (fun t : ℝ => t^4) (𝓝[≠] (0:ℝ)) using 1
    funext t
    ring
  have hπ : ∀ᶠ t : ℝ in 𝓝 (0:ℝ),|t|<Real.pi := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) Real.pi_pos] with t ht
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using ht
  have hEq : (fun t : ℝ => trigDensity t-(3-t^2/5))=ᶠ[𝓝[≠] (0:ℝ)]
      (fun t => -2*(unscaledMean (t^2/2)-(t^2/2)/5)) := by
    filter_upwards [hπ.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t hπt hnt
    have ht0 : t≠0 := by simpa only [mem_compl_iff,mem_singleton_iff] using hnt
    have hh := unscaledMean_trig |t| ⟨abs_pos.mpr ht0,hπt⟩
    rw [sq_abs] at hh
    have heven : trigDensity |t|=trigDensity t := by
      by_cases hp : 0≤t
      · rw [abs_of_nonneg hp]
      · rw [abs_of_neg (lt_of_not_ge hp),actual_trigDensity_even]
    rw [heven] at hh
    nlinarith only [hh]
  exact (hcomp.trans hscale).congr' hEq.symm (Eventually.of_forall (fun _ => rfl))

end WP.V5.CoefficientsVolume.SaddleExtension
