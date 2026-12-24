import Papers.WP.Proof.Analysis.V5TwoSidedFirstRoot
import Papers.WP.Proof.Analysis.ParameterODE
import Papers.WP.Proof.Analysis.ParameterAnalytic
import Papers.WP.Proof.Statements.Marked
/-! Full physical parameter derivatives including the origin. The actual
first-root infimum is identified on the existing open stationary domain;
no critical positive-root value is replaced or redefined. No PsiTheory
parameter is needed for these pure kernel statements. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsDifferentialProof
open Set Filter
open scoped Topology

lemma r_pos_on_stationary_domain (Y : ℝ) (hY : Y ∈ Analysis.stationaryParameterDomain) :
    0 < r Y := by
  rw [Analysis.V5.first_root_eq_stationary_on_open_domain Y hY]
  have ht := Analysis.T_root_on_stationaryParameterDomain Y hY
  linarith [hY.1,ht.1.1]

lemma r_hasDerivAt_physical (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    HasDerivAt r (-(Theta Y+2)) Y := by
  have hD := Analysis.stationaryParameterDomain_contains Y hY
  have hd := (((Analysis.T_analyticAt_on_stationaryParameterDomain Y hD).differentiableAt.hasDerivAt).sub
    (hasDerivAt_id Y)).const_mul 2
  have he : r =ᶠ[𝓝 Y] (fun x : ℝ => 2*(T x-x)) := by
    filter_upwards [Analysis.stationaryParameterDomain_isOpen.mem_nhds hD] with x hx
    exact Analysis.V5.first_root_eq_stationary_on_open_domain x hx
  convert hd.congr_of_eventuallyEq he using 1
  rw [Theta,Analysis.Theta_eq_neg_two_T_deriv Y hY]
  ring

lemma stationary_first_moment_eq_Aa_on_domain (Y : ℝ) (hY : Y ∈ Analysis.stationaryParameterDomain) :
    Analysis.stationaryWeighted (fun s => s^2) (deriv X) Y (T Y) = A Y*a Y := by
  have hr : 2*(T Y-Y)=r Y := (Analysis.V5.first_root_eq_stationary_on_open_domain Y hY).symm
  have hH : (H Y (r Y)).re = 3*Analysis.stationaryWeighted (fun s => s^2) (deriv X) Y (T Y) := by
    rw [Analysis.stationaryWeighted_kernel_path,hr]
    simp [H,Complex.ofReal_pow,Complex.mul_re]
  have hb : (barH Y 1).re=(H Y (r Y)).re/a Y := by
    rw [barH,ite_eq_right (ne_of_lt hY.1),mul_one,Complex.div_ofReal_re]
  unfold A
  rw [hb,hH]
  field_simp [(a_pos_before_y₀ Y hY.1).ne']

lemma J_sub_XR_eq_Aar_on_domain (Y : ℝ) (hY : Y ∈ Analysis.stationaryParameterDomain) :
    J Y-XR Y=A Y*a Y*r Y := by
  have hr : 2*(T Y-Y)=r Y := (Analysis.V5.first_root_eq_stationary_on_open_domain Y hY).symm
  have hJ : (∫ s : ℝ in (0)..1,X ((Y:ℂ)+(r Y:ℂ)/2*(1-(s:ℂ)^2))).re=J Y := by
    rw [←Analysis.stationaryWeighted_one_X Y,Analysis.stationaryWeighted_kernel_path,hr]
    simp
  have hM : (∫ s : ℝ in (0)..1,(s:ℂ)^2*deriv X ((Y:ℂ)+(r Y:ℂ)/2*(1-(s:ℂ)^2))).re=
      Analysis.stationaryWeighted (fun s => s^2) (deriv X) Y (T Y) := by
    rw [Analysis.stationaryWeighted_kernel_path,hr]
    simp [Complex.ofReal_pow]
  have he := congrArg Complex.re (Analysis.kernelIntegral_first_moment X X_differentiable
    (Y:ℂ) ((2*(T Y-Y):ℝ):ℂ))
  rw [hr] at he
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at he
  rw [hJ,hM,stationary_first_moment_eq_Aa_on_domain Y hY] at he
  change J Y-r Y*(A Y*a Y)=XR Y at he
  nlinarith

lemma a_real_analytic (Y : ℝ) : AnalyticAt ℝ a Y := by
  change AnalyticAt ℝ (fun t : ℝ => (deriv X t).re) Y
  exact (X_differentiable.analyticAt (Y:ℂ)).deriv.re_ofReal

lemma A_real_analytic_on_stationary_domain (Y : ℝ) (hY : Y ∈ Analysis.stationaryParameterDomain) :
    AnalyticAt ℝ A Y := by
  have ha := a_real_analytic Y
  have hr := Analysis.V5.first_root_real_analytic_on_open_domain Y hY
  have hnum := (Analysis.J_analyticAt_on_stationaryParameterDomain Y hY).sub (Analysis.XR_analyticAt Y)
  have hden : a Y*r Y ≠ 0 := mul_ne_zero (a_pos_before_y₀ Y hY.1).ne' (r_pos_on_stationary_domain Y hY).ne'
  apply (hnum.div (ha.mul hr) hden).congr
  filter_upwards [Analysis.stationaryParameterDomain_isOpen.mem_nhds hY] with x hx
  change (J x-XR x)/(a x*r x)=A x
  rw [J_sub_XR_eq_Aar_on_domain x hx]
  field_simp [(a_pos_before_y₀ x hx.1).ne',(r_pos_on_stationary_domain x hx).ne']

lemma logA_hasDerivAt_physical (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    HasDerivAt (fun x => Real.log (A x))
      (((3/2:ℝ)*Theta Y+3-1/A Y)/r Y-deriv a Y/a Y) Y := by
  have hD := Analysis.stationaryParameterDomain_contains Y hY
  have ha := a_pos Y hY
  have hr := r_pos Y hY
  have hA : 0 < A Y := div_pos (Analysis.barH_one_re_pos Y ⟨hY.1,hY.2.le⟩) (by norm_num)
  have hdF := (Analysis.J_hasDerivAt_interior Y hY).sub (XR_hasDerivAt Y)
  have hda : HasDerivAt a (deriv a Y) Y := (a_hasDerivAt Y).differentiableAt.hasDerivAt
  have hdDen := hda.mul (r_hasDerivAt_physical Y hY)
  have hd := hdF.div hdDen (mul_pos ha hr).ne'
  have he : A =ᶠ[𝓝 Y] (fun x => (J x-XR x)/(a x*r x)) := by
    filter_upwards [Analysis.stationaryParameterDomain_isOpen.mem_nhds hD] with x hx
    rw [J_sub_XR_eq_Aar_on_domain x hx]
    field_simp [(a_pos_before_y₀ x hx.1).ne',(r_pos_on_stationary_domain x hx).ne']
  have hlog := (hd.congr_of_eventuallyEq he).log hA.ne'
  convert hlog using 1
  dsimp only [Pi.mul_apply,Pi.sub_apply]
  rw [Analysis.stationary_first_moment_eq_Aa Y hY,Analysis.J_sub_XR_eq_Aar Y hY,
    Theta,Analysis.Theta_eq_neg_two_T_deriv Y hY]
  field_simp [ha.ne',hr.ne',hA.ne']
  ring

lemma logZ_hasDerivAt_physical (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    HasDerivAt (fun x => Real.log (Z x)) (-1/(A Y*r Y)) Y := by
  have hD := Analysis.stationaryParameterDomain_contains Y hY
  have ha := a_pos Y hY
  have hr := r_pos Y hY
  have hA : 0 < A Y := div_pos (Analysis.barH_one_re_pos Y ⟨hY.1,hY.2.le⟩) (by norm_num)
  have hda : HasDerivAt a (deriv a Y) Y := (a_hasDerivAt Y).differentiableAt.hasDerivAt
  have hd := ((logA_hasDerivAt_physical Y hY).add (hda.log ha.ne')).add
    (((r_hasDerivAt_physical Y hY).log hr.ne').const_mul (3/2:ℝ))
  have hAn : ∀ᶠ x in 𝓝 Y, 0 < A x :=
    (A_real_analytic_on_stationary_domain Y hD).continuousAt.tendsto.eventually (eventually_gt_nhds hA)
  have he : (fun x => Real.log (Z x)) =ᶠ[𝓝 Y]
      (fun x => Real.log (A x)+Real.log (a x)+(3/2:ℝ)*Real.log (r x)) := by
    filter_upwards [Analysis.stationaryParameterDomain_isOpen.mem_nhds hD,hAn] with x hx hAx
    have hax := a_pos_before_y₀ x hx.1
    have hrx := r_pos_on_stationary_domain x hx
    rw [Z,Real.rpow_eq_pow,Real.log_mul (mul_ne_zero hAx.ne' hax.ne') (Real.rpow_pos_of_pos hrx (3/2:ℝ)).ne',
      Real.log_mul hAx.ne' hax.ne',Real.log_rpow hrx]
  convert hd.congr_of_eventuallyEq he using 1
  rw [Theta,Analysis.Theta_eq_neg_two_T_deriv Y hY]
  field_simp [ha.ne',hr.ne',hA.ne']
  ring

theorem root_action_derivatives_proved (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    deriv r Y = -(Theta Y+2) ∧ deriv (fun t => Real.log (Z t)) Y = -1/(A Y*r Y) :=
  ⟨(r_hasDerivAt_physical Y hY).deriv,(logZ_hasDerivAt_physical Y hY).deriv⟩

end WP.V5.FoundationsDifferentialProof
