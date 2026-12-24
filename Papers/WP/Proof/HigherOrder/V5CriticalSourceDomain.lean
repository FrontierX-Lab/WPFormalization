import Papers.WP.Proof.HigherOrder.V5ActualOrdinaryMarkedSource

set_option maxHeartbeats 2000000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

/-- Positive critical kernel units give one genuine product neighborhood in
the natural source domain. The conclusion is proved for the actual inverse,
not postulated as an admissible-contour field. -/
lemma critical_tilts_in_kernel_source_domain (P : PsiTheory) (d : CriticalGaussianCoordinateData)
    (Ωk Ωf : Set ℂ) (R Q Ah : ℂ → ℂ) (hΩk : IsOpen Ωk) (hΩf : IsOpen Ωf)
    (hk : (y₀:ℂ) ∈ Ωk) (hf : (y₀:ℂ) ∈ Ωf)
    (hR : AnalyticOnNhd ℂ R Ωk) (hQ : AnalyticOnNhd ℂ Q Ωk) (hAh : AnalyticOnNhd ℂ Ah Ωk)
    (hR0 : R y₀ = 0) (hRd : deriv R y₀ = -3)
    (hQc : Q y₀ = (Theta y₀:ℂ)) (hAc : Ah y₀ = (A y₀:ℂ)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < y₀ ∧ ∀ δ ∈ Ioo (0:ℝ) ρ, ∀ u : ℂ, ‖u‖ < ρ →
      d.tiltPoint (δ:ℂ) u ∈ kernelSourceDomain P Ωk Ωf R Q Ah := by
  let J : ℂ × ℂ → ℂ := fun v => (y₀:ℂ)-v.1*d.q v
  let UA : ℂ × ℂ → ℂ := fun v => -d.q v*complexAUnit (J v)
  let UR : ℂ × ℂ → ℂ := fun v => -d.q v*dslope R (y₀:ℂ) (J v)/(r 0:ℂ)
  let UAh : ℂ × ℂ → ℂ := fun v => Ah (J v)/(A 0:ℂ)
  let UQ : ℂ × ℂ → ℂ := fun v => Ah (J v)*Q (J v)/((A 0*Theta 0:ℝ):ℂ)
  have hJ : AnalyticAt ℂ J (0,0) := analyticAt_const.sub (analyticAt_fst.mul d.q_analytic)
  have hJ0 : J (0,0) = (y₀:ℂ) := by simp only [J,zero_mul,sub_zero]
  have hUa : AnalyticAt ℂ UA (0,0) :=
    d.q_analytic.neg.mul ((complexAUnit_analytic _ (mem_univ _)).comp_of_eq hJ hJ0)
  have hUr : AnalyticAt ℂ UR (0,0) :=
    (d.q_analytic.neg.mul ((dslope_analyticOnNhd_complex Ωk hΩk R hR y₀ hk _ hk).comp_of_eq hJ hJ0)).div_const
  have hUAh : AnalyticAt ℂ UAh (0,0) := ((hAh _ hk).comp_of_eq hJ hJ0).div_const
  have hUQ : AnalyticAt ℂ UQ (0,0) :=
    (((hAh _ hk).comp_of_eq hJ hJ0).mul ((hQ _ hk).comp_of_eq hJ hJ0)).div_const
  have hD2 : deriv (deriv X) (y₀:ℂ) = (-(criticalB:ℝ):ℂ) := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero] using X_second_critical_value
  have hA0 := marked_A_pos 0 ⟨le_rfl,y₀_pos.le⟩
  have hAcpos := marked_A_pos y₀ ⟨y₀_pos.le,le_rfl⟩
  have hT0 := marked_Theta_pos 0 ⟨le_rfl,y₀_pos.le⟩
  have hTcpos := marked_Theta_pos y₀ ⟨y₀_pos.le,le_rfl⟩
  have hr0 := r_pos 0 ⟨le_rfl,y₀_pos⟩
  have hUa0 : 0 < (UA (0,0)).re := by
    simpa [UA,J,d.q_zero,complexAUnit,dslope_same,hD2] using criticalB_pos
  have hUr0 : 0 < (UR (0,0)).re := by
    simpa [UR,J,d.q_zero,dslope_same,hRd] using (div_pos (by norm_num : (0:ℝ)<3) hr0)
  have hUAh0 : 0 < (UAh (0,0)).re := by
    simpa only [UAh,hJ0,hAc,←Complex.ofReal_div,Complex.ofReal_re] using div_pos hAcpos hA0
  have hUQ0 : 0 < (UQ (0,0)).re := by
    simpa only [UQ,hJ0,hAc,hQc,←Complex.ofReal_mul,←Complex.ofReal_div,Complex.ofReal_re] using
      div_pos (mul_pos hAcpos hTcpos) (mul_pos hA0 hT0)
  have hJk : ∀ᶠ v : ℂ × ℂ in 𝓝 (0,0), J v ∈ Ωk :=
    hJ.continuousAt.eventually (by rw [hJ0];exact hΩk.mem_nhds hk)
  have hJf : ∀ᶠ v : ℂ × ℂ in 𝓝 (0,0), J v ∈ Ωf :=
    hJ.continuousAt.eventually (by rw [hJ0];exact hΩf.mem_nhds hf)
  have hAp := (Complex.continuous_re.continuousAt.comp hUAh.continuousAt).tendsto.eventually (eventually_gt_nhds hUAh0)
  have hDp := (Complex.continuous_re.continuousAt.comp hUa.continuousAt).tendsto.eventually (eventually_gt_nhds hUa0)
  have hRp := (Complex.continuous_re.continuousAt.comp hUr.continuousAt).tendsto.eventually (eventually_gt_nhds hUr0)
  have hQp := (Complex.continuous_re.continuousAt.comp hUQ.continuousAt).tendsto.eventually (eventually_gt_nhds hUQ0)
  have hgood : ∀ᶠ v : ℂ × ℂ in 𝓝 (0,0), J v ∈ Ωk ∧ J v ∈ Ωf ∧
      0 < (UAh v).re ∧ 0 < (UA v).re ∧ 0 < (UR v).re ∧ 0 < (UQ v).re := by
    filter_upwards [hJk,hJf,hAp,hDp,hRp,hQp] with v hk hf ha hd hr hq
    exact ⟨hk,hf,ha,hd,hr,hq⟩
  obtain ⟨rj,hrj,hjoint⟩ := Metric.eventually_nhds_iff.mp hgood
  obtain ⟨Rl,hRl,hRly,hlens⟩ := d.q_planar_inverse_common_lens P
  let ρ : ℝ := min Rl rj
  have hρ : 0 < ρ := lt_min hRl hrj
  have hρl : ρ ≤ Rl := min_le_left _ _
  have hρj : ρ ≤ rj := min_le_right _ _
  refine ⟨ρ,hρ,hρl.trans_lt hRly,?_⟩
  intro δ hδ u hu
  have hl := hlens δ ⟨hδ.1,hδ.2.trans_le hρl⟩ u (hu.trans_le hρl)
  have hjp : dist ((δ:ℂ),u) ((0,0):ℂ × ℂ) < rj := by
    simpa only [←Prod.zero_eq_mk,dist_zero_right,Prod.norm_def,Complex.norm_of_nonneg hδ.1.le] using
      max_lt (hδ.2.trans_le hρj) (hu.trans_le hρj)
  obtain ⟨hyk,hyf,ha,hd,hr,hq⟩ := hjoint hjp
  have hDR : deriv X (J ((δ:ℂ),u)) = (δ:ℂ)*UA ((δ:ℂ),u) := by
    rw [←complexAUnit_factor]
    dsimp only [J,UA]
    ring
  have hRR : R (J ((δ:ℂ),u))/(r 0:ℂ) = (δ:ℂ)*UR ((δ:ℂ),u) := by
    have he := sub_smul_dslope R (y₀:ℂ) (J ((δ:ℂ),u))
    simp only [smul_eq_mul,hR0,sub_zero] at he
    rw [←he]
    dsimp only [J,UR]
    ring
  unfold kernelSourceDomain
  simp only [Set.mem_ofPred_eq,hl.2]
  exact ⟨hl.1,hyk,hyf,ha,by rw [hDR,Complex.re_ofReal_mul];exact mul_pos hδ.1 hd,
    by rw [hRR,Complex.re_ofReal_mul];exact mul_pos hδ.1 hr,hq⟩

lemma critical_tilts_in_kernel_source_component (P : PsiTheory) (d : CriticalGaussianCoordinateData)
    (Ωk Ωf : Set ℂ) (R Q Ah : ℂ → ℂ) (hΩk : IsOpen Ωk) (hΩf : IsOpen Ωf)
    (hk : ∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ωk) (hf : ∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ωf)
    (hR : AnalyticOnNhd ℂ R Ωk) (hQ : AnalyticOnNhd ℂ Q Ωk) (hAh : AnalyticOnNhd ℂ Ah Ωk)
    (hRr : ∀ Y ∈ Ico (0:ℝ) y₀, R Y = (r Y:ℂ))
    (hQr : ∀ Y ∈ Icc (0:ℝ) y₀, Q Y = (Theta Y:ℂ))
    (hAr : ∀ Y ∈ Icc (0:ℝ) y₀, Ah Y = (A Y:ℂ))
    (hR0 : R y₀ = 0) (hRd : deriv R y₀ = -3) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < y₀ ∧ ∀ δ ∈ Ioo (0:ℝ) ρ, ∀ u : ℂ, ‖u‖ < ρ →
      d.tiltPoint (δ:ℂ) u ∈ connectedComponentIn (kernelSourceDomain P Ωk Ωf R Q Ah) 0 := by
  have hc : y₀ ∈ Icc (0:ℝ) y₀ := ⟨y₀_pos.le,le_rfl⟩
  obtain ⟨ρ,hρ,hρy,hbase⟩ := critical_tilts_in_kernel_source_domain P d Ωk Ωf R Q Ah hΩk hΩf
    (hk y₀ hc) (hf y₀ hc) hR hQ hAh hR0 hRd (hQr y₀ hc) (hAr y₀ hc)
  let V : Set ℂ := Complex.ofReal '' Ico (0:ℝ) xCritical
  have hV : IsPreconnected V := isPreconnected_Ico.image _ Complex.continuous_ofReal.continuousOn
  have hV0 : (0:ℂ) ∈ V := ⟨0,⟨le_rfl,xCritical_pos_parameter⟩,Complex.ofReal_zero⟩
  have hVbase : V ⊆ kernelSourceDomain P Ωk Ωf R Q Ah := by
    rintro z ⟨x,hx,rfl⟩
    exact kernel_source_domain_contains_physical P Ωk Ωf R Q Ah hk hf hRr
      (fun Y hY => hQr Y ⟨hY.1,hY.2.le⟩) (fun Y hY => hAr Y ⟨hY.1,hY.2.le⟩) x hx
  have hVcomponent := hV.subset_connectedComponentIn hV0 hVbase
  refine ⟨ρ,hρ,hρy,?_⟩
  intro δ hδ u hu
  have hY : y₀-δ ∈ Ico (0:ℝ) y₀ := ⟨by linarith [hδ.2.trans hρy],by linarith [hδ.1]⟩
  have hx : XR (y₀-δ) ∈ Ico (0:ℝ) xCritical := ⟨XR_nonneg_interior _ hY,
    XR_strictMonoOn hY.2.le (by simp) hY.2⟩
  have hcenter : d.tiltPoint (δ:ℂ) 0 = (XR (y₀-δ):ℂ) := by
    simp only [CriticalGaussianCoordinateData.tiltPoint,mul_zero,zero_mul,Complex.exp_zero,mul_one,
      ←Complex.ofReal_sub,X_eq_ofReal_XR]
  have hcenterC : d.tiltPoint (δ:ℂ) 0 ∈ connectedComponentIn (kernelSourceDomain P Ωk Ωf R Q Ah) 0 := by
    rw [hcenter]
    exact hVcomponent ⟨XR (y₀-δ),hx,rfl⟩
  let W : Set ℂ := d.tiltPoint (δ:ℂ) '' Metric.ball (0:ℂ) ρ
  have hW : IsPreconnected W := (convex_ball (0:ℂ) ρ).isPreconnected.image _ (by
    intro z hz
    unfold CriticalGaussianCoordinateData.tiltPoint
    fun_prop)
  have hW0 : d.tiltPoint (δ:ℂ) 0 ∈ W := ⟨0,Metric.mem_ball_self hρ,rfl⟩
  have hWbase : W ⊆ kernelSourceDomain P Ωk Ωf R Q Ah := by
    rintro z ⟨w,hw,rfl⟩
    exact hbase δ hδ w (by simpa only [Metric.mem_ball,dist_zero_right] using hw)
  rw [connectedComponentIn_eq hcenterC]
  exact hW.subset_connectedComponentIn hW0 hWbase ⟨u,by simpa only [Metric.mem_ball,dist_zero_right] using hu,rfl⟩

end WP.HigherOrder.V5
