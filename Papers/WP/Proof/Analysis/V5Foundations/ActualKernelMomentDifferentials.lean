import Papers.WP.Proof.Analysis.V5Foundations.ActualRootActionDifferentials
import Papers.WP.Proof.Analysis.ComplexKernelGeometricBounds
import Papers.WP.Proof.HigherOrder.V5NoncriticalKernelRestriction
import Papers.WP.Proof.Analysis.V5TwoSidedExtensionTrace
import Papers.WP.Proof.Analysis.RealAnalyticTrace
import Papers.WP.Proof.Analysis.ThetaDifferential
/-! P-free analytic identification of the actual total kernel weight near
the origin, followed by the full PF10 derivatives. The complex kernel input
is produced internally; no polynomial/model/Theta conclusion is a premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace WP.V5.FoundationsDifferentialProof
open Set Filter PowerSeries WP.Analysis WP.HigherOrder WP.HigherOrder.V5
open scoped Topology

lemma kernel_scalar_inputs_noncritical (R : ℂ → ℂ)
    (hR0 : R (y₀:ℂ) = 0) (Y : ℝ) (hy : Y ≠ y₀) (ha : a Y ≠ 0)
    (hunit : complexAUnit (Y:ℂ) ≠ 0) (hr : R (Y:ℂ) = (r Y:ℂ)) :
    ComplexCanonical.kernelA R (Y:ℂ) = (A Y:ℂ) ∧
      ∀ l, complexWeightCoeff R l (Y:ℂ) = (weight Y l:ℂ) := by
  have hK : ∀ n, regularizedKernelCoeff K R n (Y:ℂ) = WP.coeff (barK Y) n := by
    intro n
    rw [regularized_kernel_coeff_noncritical K R K_zero hR0 Y hy ha hunit hr n]
    congr 1
    funext w
    simp only [barK,ite_eq_right hy]
  have hθ : ∀ n, complexThetaCoeff R n (Y:ℂ) = (theta Y n:ℂ) := by
    intro n
    have he : complexKernelSeries R (Y:ℂ) = taylor (barK Y) := by
      ext m
      simp only [complexKernelSeries,PowerSeries.coeff_mk,taylor_coeff]
      exact hK m
    have hb : AnalyticAt ℂ (barK Y) 0 := (barK_differentiable Y).analyticAt 0
    have h0 : barK Y 0 ≠ 0 := by
      have haC : (a Y:ℂ) ≠ 0 := by exact_mod_cast ha
      simp only [barK,ite_eq_right hy,mul_zero,K_zero,derivX_ofReal,div_self haC,ne_eq]
      exact one_ne_zero
    rw [complexThetaCoeff,he,←taylor_inv hb h0,taylor_coeff]
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using realCoefficients_inv hb h0 (barK_realCoefficients Y) n
  refine ⟨?_,?_⟩
  · unfold ComplexCanonical.kernelA
    rw [regularized_kernel_value_noncritical H R H_zero hR0 Y ha hunit hr 1]
    have hh : H (Y:ℂ) ((r Y:ℂ)*1)/(a Y:ℂ) = barH Y 1 := by simp only [barH,ite_eq_right hy]
    rw [hh]
    have hre : barH Y 1 = ((barH Y 1).re:ℂ) := by
      apply Complex.ext
      · rfl
      · simpa only [Complex.ofReal_im] using barH_one_im_zero Y
    rw [hre]
    simp only [A,Complex.ofReal_div,Complex.ofReal_ofNat]
  · intro l
    unfold complexWeightCoeff
    rw [hθ l]
    by_cases hl : l=0
    · simp only [ite_eq_left hl,weight,Complex.ofReal_sub,Complex.ofReal_zero]
    · rw [ite_eq_right hl,hθ (l-1)]
      simp only [weight,ite_eq_right hl,Complex.ofReal_sub]

lemma Theta_real_analytic_physical (Y : ℝ) (hY : Y ∈ Ico (0:ℝ) y₀) :
    AnalyticAt ℝ Theta Y := by
  obtain ⟨Ω,R,ρ,C,hΩ,hΩv,hcover,hρ,hC,hR,hunit,hraw,hR0,hRd,hcoef,hmatch,hbound,hcrit⟩ :=
    common_complex_geometric_kernel_bounds
  have hYΩ := hcover Y ⟨hY.1,hY.2.le⟩
  have htrace := WP.Analysis.V5.actual_first_root_extension_two_sided_trace R Y hY (hR _ hYΩ) hraw
  have hs : Summable (fun l : ℕ => C/ρ^l) := by
    have hρp : 0 < ρ := zero_lt_one.trans hρ
    have hq : ‖(ρ⁻¹:ℝ)‖ < 1 := by
      rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hρp)]
      exact (inv_lt_one₀ hρp).2 hρ
    simpa only [inv_pow,div_eq_mul_inv] using (summable_geometric_of_norm_lt_one hq).mul_left C
  let Q : ℂ → ℂ := fun z => ∑' l : ℕ, complexWeightCoeff R l z
  have hQa : AnalyticOnNhd ℂ Q Ω :=
    (Complex.differentiableOn_tsum_of_summable_norm hs
      (fun l => ((hcoef l).2.1).differentiableOn) hΩ (fun l z hz => (hbound z hz l).2.1)).analyticOnNhd hΩ
  apply analyticAt_real_of_complex_trace Q Theta Y (hQa _ hYΩ)
  have hΩr : ∀ᶠ v : ℝ in 𝓝 Y, (v:ℂ) ∈ Ω :=
    (Complex.continuous_ofReal.tendsto Y).eventually (hΩ.mem_nhds hYΩ)
  filter_upwards [htrace,hΩr,eventually_lt_nhds hY.2] with v hv hvΩ hvlt
  have hinputs := kernel_scalar_inputs_noncritical R hR0 v hvlt.ne
    (a_pos_before_y₀ v hvlt).ne' (hunit _ hvΩ).1 hv
  dsimp [Q,Theta]
  rw [Complex.ofReal_tsum]
  congr 1
  funext l
  exact hinputs.2 l

lemma Theta_eq_T_deriv_near (Y : ℝ) (hY : Y ∈ Ico (0:ℝ) y₀) :
    Theta =ᶠ[𝓝 Y] (fun x => -2*deriv T x) := by
  have hD := stationaryParameterDomain_contains Y hY
  have hTheta := Theta_real_analytic_physical Y hY
  have hT : AnalyticAt ℝ (fun x => -2*deriv T x) Y :=
    analyticAt_const.mul (T_analyticAt_on_stationaryParameterDomain Y hD).deriv
  have hright : ∀ᶠ x : ℝ in 𝓝[>] Y, Theta x = -2*deriv T x := by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hY.2).filter_mono nhdsWithin_le_nhds] with x hx hxy
    exact Theta_eq_neg_two_T_deriv x ⟨hY.1.trans hx.le,hxy⟩
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] Y) (𝓝[≠] Y) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    change x ≠ Y
    exact ne_of_gt hx
  exact (hTheta.frequently_eq_iff_eventually_eq hT).mp (ht.frequently hright.frequently)

lemma logTheta_hasDerivAt_physical (Y : ℝ) (hY : Y ∈ Ico (0:ℝ) y₀) :
    HasDerivAt (fun x => Real.log (Theta x))
      (deriv a Y/a Y+(2*Theta Y+1-2*moment₁ Y)/r Y) Y := by
  have ht := T_deriv_neg_interior Y hY
  have hd₂ : HasDerivAt (deriv T) (iteratedDeriv 2 T Y) Y := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero,iteratedDeriv_one] using
      (T_analyticAt_interior Y hY).deriv.differentiableAt.hasDerivAt
  have hd := (hd₂.const_mul (-2:ℝ)).congr_of_eventuallyEq (Theta_eq_T_deriv_near Y hY)
  have hpos : 0 < Theta Y := by
    rw [Theta,Theta_eq_neg_two_T_deriv Y hY]
    linarith
  have hq : (-2*iteratedDeriv 2 T Y)/Theta Y = iteratedDeriv 2 T Y/deriv T Y := by
    rw [Theta,Theta_eq_neg_two_T_deriv Y hY]
    field_simp [ht.ne]
  have hlog := hd.log hpos.ne'
  rw [hq,T_second_logarithmic_deriv Y hY] at hlog
  convert hlog using 1
  rw [Theta,Theta_eq_neg_two_T_deriv Y hY]
  change _ = deriv a Y/a Y+(-4*deriv T Y+1-2*moment₁ Y)/r Y
  ring

theorem kernel_moment_derivatives_proved (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    deriv (fun t => Real.log (Theta t)) Y = deriv a Y/a Y+(2*Theta Y+1-2*moment₁ Y)/r Y ∧
      deriv (fun t => Real.log (A t)) Y = (3*Theta Y/2+3-1/A Y)/r Y-deriv a Y/a Y := by
  refine ⟨(logTheta_hasDerivAt_physical Y hY).deriv,?_⟩
  convert (logA_hasDerivAt_physical Y hY).deriv using 1
  ring

end WP.V5.FoundationsDifferentialProof
