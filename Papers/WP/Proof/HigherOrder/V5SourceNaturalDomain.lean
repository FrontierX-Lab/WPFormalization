import Papers.WP.Proof.HigherOrder.V5ActualSourceLogFormula

set_option maxHeartbeats 1600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter
open scoped Topology

/-- The natural branch domain uses ordinary analytic kernel values only.
No coefficient or asymptotic bound enters this definition. -/
def kernelSourceDomain (P : PsiTheory) (Ωk Ωf : Set ℂ) (R Q Ah : ℂ → ℂ) : Set ℂ :=
  {z | ‖z‖ < xCritical ∧ PositiveConvolution.planarInverse P z ∈ Ωk ∧
    PositiveConvolution.planarInverse P z ∈ Ωf ∧
    0 < (Ah (PositiveConvolution.planarInverse P z)/(A 0:ℂ)).re ∧
    0 < (deriv X (PositiveConvolution.planarInverse P z)).re ∧
    0 < (R (PositiveConvolution.planarInverse P z)/(r 0:ℂ)).re ∧
    0 < (Ah (PositiveConvolution.planarInverse P z)*Q (PositiveConvolution.planarInverse P z)/
      ((A 0*Theta 0:ℝ):ℂ)).re}

lemma kernel_source_domain_open_and_analytic (P : PsiTheory) (p : ℕ)
    (Ωk Ωf : Set ℂ) (R Q Ah : ℂ → ℂ) (hΩk : IsOpen Ωk) (hΩf : IsOpen Ωf)
    (hR : AnalyticOnNhd ℂ R Ωk) (hQ : AnalyticOnNhd ℂ Q Ωk) (hAh : AnalyticOnNhd ℂ Ah Ωk) :
    IsOpen (kernelSourceDomain P Ωk Ωf R Q Ah) ∧
      AnalyticOnNhd ℂ (kernelSourcePhase P R Ah) (kernelSourceDomain P Ωk Ωf R Q Ah) ∧
      AnalyticOnNhd ℂ (kernelSourceAmplitude P p R Q Ah) (kernelSourceDomain P Ωk Ωf R Q Ah) := by
  have hpoint (z : ℂ) (hz : z ∈ kernelSourceDomain P Ωk Ωf R Q Ah) :
      AnalyticAt ℂ (fun w => Ah (PositiveConvolution.planarInverse P w)/(A 0:ℂ)) z ∧
      AnalyticAt ℂ (fun w => deriv X (PositiveConvolution.planarInverse P w)) z ∧
      AnalyticAt ℂ (fun w => R (PositiveConvolution.planarInverse P w)/(r 0:ℂ)) z ∧
      AnalyticAt ℂ (fun w => Ah (PositiveConvolution.planarInverse P w)*Q (PositiveConvolution.planarInverse P w)/
        ((A 0*Theta 0:ℝ):ℂ)) z := by
    have hY := PositiveConvolution.planarInverse_analyticAt P z hz.1
    have hRa := (hR _ hz.2.1).comp hY
    have hQa := (hQ _ hz.2.1).comp hY
    have hAa := (hAh _ hz.2.1).comp hY
    exact ⟨hAa.div_const,((X_differentiable.analyticAt _).deriv).comp hY,hRa.div_const,
      (hAa.mul hQa).div_const⟩
  refine ⟨?_,?_,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hYa := PositiveConvolution.planarInverse_analyticAt P z hz.1
    obtain ⟨hA,hD,hRt,hQt⟩ := hpoint z hz
    have hAk := hYa.continuousAt.eventually (hΩk.mem_nhds hz.2.1)
    have hAf := hYa.continuousAt.eventually (hΩf.mem_nhds hz.2.2.1)
    have hAp := (Complex.continuous_re.continuousAt.comp hA.continuousAt).tendsto.eventually
      (eventually_gt_nhds hz.2.2.2.1)
    have hDp := (Complex.continuous_re.continuousAt.comp hD.continuousAt).tendsto.eventually
      (eventually_gt_nhds hz.2.2.2.2.1)
    have hRp := (Complex.continuous_re.continuousAt.comp hRt.continuousAt).tendsto.eventually
      (eventually_gt_nhds hz.2.2.2.2.2.1)
    have hQp := (Complex.continuous_re.continuousAt.comp hQt.continuousAt).tendsto.eventually
      (eventually_gt_nhds hz.2.2.2.2.2.2)
    have hball := Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball 0 xCritical by
      simpa only [Metric.mem_ball,dist_zero_right] using hz.1)
    filter_upwards [hball,hAk,hAf,hAp,hDp,hRp,hQp] with w hw hk hf ha hd hr hq
    exact ⟨by simpa only [Metric.mem_ball,dist_zero_right] using hw,hk,hf,ha,hd,hr,hq⟩
  · intro z hz
    obtain ⟨hA,hD,hRt,_hQt⟩ := hpoint z hz
    exact ((hA.clog (Or.inl hz.2.2.2.1)).neg.sub (hD.clog (Or.inl hz.2.2.2.2.1))).sub
      (analyticAt_const.mul (hRt.clog (Or.inl hz.2.2.2.2.2.1)))
  · intro z hz
    obtain ⟨_hA,_hD,hRt,hQt⟩ := hpoint z hz
    exact ((analyticAt_const.mul (hRt.clog (Or.inl hz.2.2.2.2.2.1))).add
      (analyticAt_const.mul (hQt.clog (Or.inl hz.2.2.2.2.2.2)))).cexp

lemma kernel_source_domain_contains_physical (P : PsiTheory) (Ωk Ωf : Set ℂ) (R Q Ah : ℂ → ℂ)
    (hk : ∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ωk) (hf : ∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ωf)
    (hRr : ∀ Y ∈ Ico (0:ℝ) y₀, R Y = (r Y:ℂ))
    (hQr : ∀ Y ∈ Ico (0:ℝ) y₀, Q Y = (Theta Y:ℂ))
    (hAr : ∀ Y ∈ Ico (0:ℝ) y₀, Ah Y = (A Y:ℂ)) :
    ∀ x ∈ Ico (0:ℝ) xCritical, (x:ℂ) ∈ kernelSourceDomain P Ωk Ωf R Q Ah := by
  intro x hx
  have hY := (inverseY_branch x hx).1
  have hYc : inverseY x ∈ Icc (0:ℝ) y₀ := ⟨hY.1,hY.2.le⟩
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) y₀ := ⟨le_rfl,y₀_pos.le⟩
  have hA0 := WP.Analysis.marked_A_pos 0 h0
  have hAY := WP.Analysis.marked_A_pos (inverseY x) hYc
  have hT0 := WP.Analysis.marked_Theta_pos 0 h0
  have hTY := WP.Analysis.marked_Theta_pos (inverseY x) hYc
  have hr0 := r_pos 0 ⟨le_rfl,y₀_pos⟩
  have hrY := r_pos (inverseY x) hY
  unfold kernelSourceDomain
  simp only [Set.mem_ofPred_eq,PositiveConvolution.planarInverse_ofReal P x hx,hRr _ hY,hQr _ hY,hAr _ hY,
    derivX_ofReal,←Complex.ofReal_div,←Complex.ofReal_mul,Complex.ofReal_re]
  exact ⟨by simpa only [Complex.norm_of_nonneg hx.1] using hx.2,hk _ hYc,hf _ hYc,
    div_pos hAY hA0,a_pos _ hY,div_pos hrY hr0,div_pos (mul_pos hAY hTY) (mul_pos hA0 hT0)⟩

end WP.HigherOrder.V5
