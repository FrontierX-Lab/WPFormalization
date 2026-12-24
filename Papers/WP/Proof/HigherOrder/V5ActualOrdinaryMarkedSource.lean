import Papers.WP.Proof.HigherOrder.V5SourceNaturalDomain
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining2.JointFiniteModelDefinitions

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology

lemma kernel_source_origin_normalizations (P : PsiTheory) (p : ℕ) (R Q Ah : ℂ → ℂ)
    (hRr : ∀ Y ∈ Ico (0:ℝ) y₀, R Y = (r Y:ℂ))
    (hQr : ∀ Y ∈ Ico (0:ℝ) y₀, Q Y = (Theta Y:ℂ))
    (hAr : ∀ Y ∈ Ico (0:ℝ) y₀, Ah Y = (A Y:ℂ)) :
    kernelSourcePhase P R Ah 0 = 0 ∧ kernelSourceAmplitude P p R Q Ah 0 = 1 := by
  have h0 : (0:ℝ) ∈ Ico (0:ℝ) y₀ := ⟨le_rfl,y₀_pos⟩
  have hR0 : R 0 = (r 0:ℂ) := by simpa only [Complex.ofReal_zero] using hRr 0 h0
  have hQ0 : Q 0 = (Theta 0:ℂ) := by simpa only [Complex.ofReal_zero] using hQr 0 h0
  have hAh0 : Ah 0 = (A 0:ℂ) := by simpa only [Complex.ofReal_zero] using hAr 0 h0
  have hr0 : (r 0:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (r_pos 0 h0).ne'
  have hA0 : (A 0:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (WP.Analysis.marked_A_pos 0 ⟨le_rfl,y₀_pos.le⟩).ne'
  have hAT0 : ((A 0*Theta 0:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (mul_pos (WP.Analysis.marked_A_pos 0 ⟨le_rfl,y₀_pos.le⟩)
      (WP.Analysis.marked_Theta_pos 0 ⟨le_rfl,y₀_pos.le⟩)).ne'
  constructor
  · unfold kernelSourcePhase
    rw [PositiveConvolution.planarInverse_zero,hR0,hAh0,div_self hr0,div_self hA0]
    have ha0 : deriv X (0:ℂ) = 1 := by simpa only [Complex.ofReal_zero,a_zero,Complex.ofReal_one] using derivX_ofReal 0
    rw [ha0,Complex.log_one]
    ring
  · unfold kernelSourceAmplitude
    rw [PositiveConvolution.planarInverse_zero,hR0,hQ0,hAh0,div_self hr0,←Complex.ofReal_mul,div_self hAT0,
      Complex.log_one,mul_zero,mul_zero,add_zero,Complex.exp_zero]

lemma kernel_source_ordinary_germs (P : PsiTheory) (p : ℕ)
    (Ωk Ωf : Set ℂ) (R Q Ah : ℂ → ℂ) (hΩk : IsOpen Ωk) (hΩf : IsOpen Ωf)
    (hk : ∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ωk) (hf : ∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ωf)
    (hR : AnalyticOnNhd ℂ R Ωk) (hQ : AnalyticOnNhd ℂ Q Ωk) (hAh : AnalyticOnNhd ℂ Ah Ωk)
    (hRr : ∀ Y ∈ Ico (0:ℝ) y₀, R Y = (r Y:ℂ))
    (hQr : ∀ Y ∈ Ico (0:ℝ) y₀, Q Y = (Theta Y:ℂ))
    (hAr : ∀ Y ∈ Ico (0:ℝ) y₀, Ah Y = (A Y:ℂ)) :
    ∃ U : Set ℂ, U = connectedComponentIn (kernelSourceDomain P Ωk Ωf R Q Ah) 0 ∧
      OrdinaryMarkedSourceGerms p Ωf U (kernelSourcePhase P R Ah) (kernelSourceAmplitude P p R Q Ah)
        (PositiveConvolution.planarInverse P) := by
  obtain ⟨hbase,hSa,hBa⟩ := kernel_source_domain_open_and_analytic P p Ωk Ωf R Q Ah hΩk hΩf hR hQ hAh
  have hphys := kernel_source_domain_contains_physical P Ωk Ωf R Q Ah hk hf hRr hQr hAr
  have hx0 : (0:ℝ) ∈ Ico (0:ℝ) xCritical := ⟨le_rfl,WP.Analysis.xCritical_pos_parameter⟩
  have hzero : (0:ℂ) ∈ kernelSourceDomain P Ωk Ωf R Q Ah := by
    simpa only [Complex.ofReal_zero] using hphys 0 hx0
  let U := connectedComponentIn (kernelSourceDomain P Ωk Ωf R Q Ah) (0:ℂ)
  have hUbase : U ⊆ kernelSourceDomain P Ωk Ωf R Q Ah := connectedComponentIn_subset _ _
  let V : Set ℂ := Complex.ofReal '' Ico (0:ℝ) xCritical
  have hV : IsPreconnected V := isPreconnected_Ico.image _ Complex.continuous_ofReal.continuousOn
  have hV0 : (0:ℂ) ∈ V := ⟨0,hx0,Complex.ofReal_zero⟩
  have hVU : V ⊆ U := hV.subset_connectedComponentIn hV0 (by rintro z ⟨x,hx,rfl⟩;exact hphys x hx)
  have hcover : ∀ x ∈ Ico (0:ℝ) xCritical, (x:ℂ) ∈ U := fun x hx => hVU ⟨x,hx,rfl⟩
  have hS0 := (kernel_source_origin_normalizations P p R Q Ah hRr hQr hAr).1
  have hB0 := (kernel_source_origin_normalizations P p R Q Ah hRr hQr hAr).2
  have hSd : deriv (kernelSourcePhase P R Ah) 0 = 2 := by
    obtain ⟨T,hT,_hT0,hTd,hTr⟩ := WP.Analysis.exists_extractionS_origin_complex_extension
    have hreal : HasDerivAt (fun t : ℝ => (T t).re) 2 0 := by
      simpa [hTd] using hT.differentiableAt.hasDerivAt.real_of_complex
    have hb : 0 < xCritical/2 := half_pos WP.Analysis.xCritical_pos_parameter
    have hbx : xCritical/2 < xCritical := half_lt_self WP.Analysis.xCritical_pos_parameter
    have hd := WP.Analysis.complex_deriv_eq_of_real_interval_germ 0 (xCritical/2) 0 2
      (kernelSourcePhase P R Ah) (fun t : ℝ => (T t).re) hb ⟨le_rfl,hb.le⟩
      (hSa 0 hzero).differentiableAt hreal (by
        filter_upwards [hTr.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hI
        rw [kernel_source_phase_physical P R Ah hRr hAr t ⟨hI.1,hI.2.trans_lt hbx⟩,ht hI.1]
        simp only [Complex.ofReal_re])
    simpa only [Complex.ofReal_zero,Complex.ofReal_ofNat] using hd
  refine ⟨U,rfl,hbase.connectedComponentIn,isPreconnected_connectedComponentIn,
    (fun z hz => by simpa only [Metric.mem_ball,dist_zero_right] using (hUbase hz).1),hcover,
    hSa.mono hUbase,hBa.mono hUbase,?_,hS0,hSd,hB0,PositiveConvolution.planarInverse_zero P,?_,?_⟩
  · intro z hz
    exact PositiveConvolution.planarInverse_analyticAt P z (hUbase hz).1
  · intro z hz
    exact ⟨(hUbase hz).2.2.1,PositiveConvolution.X_planarInverse_eq P z (hUbase hz).1,
      kernel_source_amplitude_nonzero P p R Q Ah z⟩
  · intro x hx
    exact ⟨kernel_source_phase_physical P R Ah hRr hAr x hx,
      kernel_source_amplitude_physical P p R Q Ah hRr hQr hAr x hx,
      PositiveConvolution.planarInverse_ofReal P x hx⟩

lemma actual_ordinary_marked_source (P : PsiTheory) (p : ℕ) (Ωf : Set ℂ) (hΩf : IsOpen Ωf)
    (hf : ∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ωf) :
    ∃ (Ωk : Set ℂ) (R Q Ah : ℂ → ℂ) (U : Set ℂ),
      IsOpen Ωk ∧ (∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ωk) ∧
      AnalyticOnNhd ℂ R Ωk ∧ AnalyticOnNhd ℂ Q Ωk ∧ AnalyticOnNhd ℂ Ah Ωk ∧
      (∀ Y ∈ Ico (0:ℝ) y₀, R Y = (r Y:ℂ) ∧ Q Y = (Theta Y:ℂ) ∧ Ah Y = (A Y:ℂ)) ∧
      R y₀ = 0 ∧ deriv R y₀ = -3 ∧
      U = connectedComponentIn (kernelSourceDomain P Ωk Ωf R Q Ah) 0 ∧
      OrdinaryMarkedSourceGerms p Ωf U (kernelSourcePhase P R Ah) (kernelSourceAmplitude P p R Q Ah)
        (PositiveConvolution.planarInverse P) := by
  obtain ⟨Ωk,hΩk,hk,R,Q,Ah,hR,hQ,hAh,_hkh,hmatch,_hunit,hraw,hR0,hRd⟩ :=
    WP.Analysis.common_holomorphic_normalized_kernel_data
  have hQr : ∀ Y ∈ Ico (0:ℝ) y₀, Q Y = (Theta Y:ℂ) := fun Y hY => (hmatch Y ⟨hY.1,hY.2.le⟩).1
  have hAr : ∀ Y ∈ Ico (0:ℝ) y₀, Ah Y = (A Y:ℂ) := fun Y hY => (hmatch Y ⟨hY.1,hY.2.le⟩).2.1
  obtain ⟨U,hU,hordinary⟩ := kernel_source_ordinary_germs P p Ωk Ωf R Q Ah hΩk hΩf hk hf hR hQ hAh hraw hQr hAr
  exact ⟨Ωk,R,Q,Ah,U,hΩk,hk,hR,hQ,hAh,fun Y hY => ⟨hraw Y hY,hQr Y hY,hAr Y hY⟩,hR0,hRd,hU,hordinary⟩

end WP.HigherOrder.V5
