import Papers.WP.Proof.HigherOrder.V5FiniteMarkedLocalComplete
import Papers.WP.Proof.Volumes.ExtractionPhaseOrigin
import Papers.WP.Proof.Volumes.ExtractionAmplitude

noncomputable section
namespace WP.Analysis.V5
open Set Filter
open scoped Topology

lemma real_log_analyticAt_of_pos (f : ℝ → ℝ) (x : ℝ)
    (hf : AnalyticAt ℝ f x) (hp : 0 < f x) : AnalyticAt ℝ (fun y => Real.log (f y)) x := by
  have hc : AnalyticAt ℝ (fun y => (f y:ℂ)) x := (Complex.ofRealCLM.analyticAt _).comp hf
  have hl : AnalyticAt ℝ Complex.log (f x:ℂ) :=
    (analyticAt_clog (show (f x:ℂ) ∈ Complex.slitPlane from Or.inl hp)).restrictScalars
  have hlog : AnalyticAt ℝ (fun y => Complex.log (f y:ℂ)) x := hl.comp (f := fun y => (f y:ℂ)) hc
  have hre : AnalyticAt ℝ (fun y => (Complex.log (f y:ℂ)).re) x := (Complex.reCLM.analyticAt _).comp hlog
  apply hre.congr
  filter_upwards [hf.continuousAt.tendsto.eventually (eventually_gt_nhds hp)] with y hy
  rw [←Complex.ofReal_log hy.le,Complex.ofReal_re]

lemma actual_Z_real_analytic (P : PsiTheory) (Y : ℝ) (hY : Y ∈ Ico (0:ℝ) WP.y₀) :
    AnalyticAt ℝ WP.Z Y := by
  obtain ⟨hA,_hTheta⟩ := actual_A_and_Theta_real_analytic P Y hY
  have hr := first_root_real_analytic_on_open_domain Y (WP.Analysis.stationaryParameterDomain_contains Y hY)
  have ha : AnalyticAt ℝ WP.a Y := by
    apply WP.Analysis.analyticAt_real_of_complex_trace (deriv WP.X) WP.a Y (WP.X_differentiable.analyticAt Y).deriv
    exact Filter.Eventually.of_forall WP.derivX_ofReal
  exact (hA.mul ha).mul (real_rpow_analyticAt_of_pos WP.r Y (3/2) hr (WP.r_pos Y hY))

lemma actual_extraction_origin_real_analytic (P : PsiTheory) (p : ℕ) :
    AnalyticAt ℝ WP.extractionS 0 ∧ AnalyticAt ℝ (WP.extractionB p) 0 := by
  have h0 : (0:ℝ) ∈ Ico (0:ℝ) WP.y₀ := ⟨le_rfl,WP.y₀_pos⟩
  have hInv : AnalyticAt ℝ WP.inverseY 0 := WP.Analysis.inverseY_analyticAt_interior 0
    ⟨le_rfl,WP.Analysis.xCritical_pos_parameter⟩
  have hInv0 : WP.inverseY 0 = 0 := WP.Analysis.inverseY_zero_value
  have hZ : AnalyticAt ℝ WP.Z (WP.inverseY 0) := by rw [hInv0];exact actual_Z_real_analytic P 0 h0
  have hZp : 0 < WP.Z 0 := WP.Analysis.marked_Z_pos 0 h0
  constructor
  · unfold WP.extractionS
    apply real_log_analyticAt_of_pos
    · exact analyticAt_const.div (hZ.comp hInv) (by rw [hInv0];exact hZp.ne')
    · rw [hInv0]
      positivity
  · obtain ⟨hA,hTheta⟩ := actual_A_and_Theta_real_analytic P 0 h0
    have hr := first_root_real_analytic_on_open_domain 0 (WP.Analysis.stationaryParameterDomain_contains 0 h0)
    have hamp : AnalyticAt ℝ (fun Y => Real.rpow (WP.r Y) ((p:ℝ)/2)*Real.sqrt (WP.A Y*WP.Theta Y)) 0 :=
      (real_rpow_analyticAt_of_pos WP.r 0 ((p:ℝ)/2) hr (WP.r_pos 0 h0)).mul
        (WP.Analysis.real_sqrt_analyticAt_of_pos _ 0 (hA.mul hTheta)
          (mul_pos (WP.Analysis.marked_A_pos 0 ⟨le_rfl,WP.y₀_pos.le⟩)
            (WP.Analysis.marked_Theta_pos 0 ⟨le_rfl,WP.y₀_pos.le⟩)))
    unfold WP.extractionB
    have hampInv : AnalyticAt ℝ (fun Y => Real.rpow (WP.r Y) ((p:ℝ)/2)*Real.sqrt (WP.A Y*WP.Theta Y)) (WP.inverseY 0) := by
      rw [hInv0]
      exact hamp
    exact (hampInv.comp hInv).div_const

lemma actual_origin_phase_two_sided_trace (P : PsiTheory) (S : ℂ → ℂ)
    (hS : AnalyticAt ℂ S 0)
    (hSr : ∀ᶠ x : ℝ in 𝓝 0, 0 ≤ x → S (x:ℂ) = (WP.extractionS x:ℂ)) :
    (fun x : ℝ => S (x:ℂ)) =ᶠ[𝓝 0] (fun x => (WP.extractionS x:ℂ)) := by
  obtain ⟨r,hr,hreal⟩ := Metric.eventually_nhds_iff.mp hSr
  apply analytic_extension_two_sided_trace WP.extractionS S 0 (r/2) (by positivity)
    (actual_extraction_origin_real_analytic P 1).1 (by simpa only [Complex.ofReal_zero] using hS)
  intro t ht
  apply hreal
  · rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    linarith [ht.2]
  · exact ht.1

lemma actual_origin_amplitude_two_sided_trace (P : PsiTheory) (p : ℕ) (Bc : ℂ → ℂ)
    (hB : AnalyticAt ℂ Bc 0)
    (hBr : ∀ x ∈ Ico (0:ℝ) WP.xCritical, Bc (x:ℂ) = (WP.extractionB p x:ℂ)) :
    (fun x : ℝ => Bc (x:ℂ)) =ᶠ[𝓝 0] (fun x => (WP.extractionB p x:ℂ)) := by
  exact analytic_extension_two_sided_trace (WP.extractionB p) Bc 0 WP.xCritical WP.Analysis.xCritical_pos_parameter
    (actual_extraction_origin_real_analytic P p).2 (by simpa only [Complex.ofReal_zero] using hB) hBr

end WP.Analysis.V5
