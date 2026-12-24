import Papers.WP.Proof.HigherOrder.V5ActualGlobalPhase

set_option maxHeartbeats 2400000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

/-- The actual normalized chart has the genuine critical Gaussian jets.
The only normalizing input is the proved physical square-root identity. -/
lemma actual_phase_critical_jets {d : ℝ} (F : ActualGaussianUnits d)
    (V : Set ℂ) (hV : IsOpen V) (hcritV : (y₀:ℂ) ∈ V)
    (hVsub : V ⊆ F.parameterDomain) (r : ℝ) (hr : 0 < r) (q : ℂ × ℂ → ℂ)
    (hq : AnalyticOnNhd ℂ q (V ×ˢ Metric.ball 0 r))
    (haxis : ∀ Y ∈ V, q (Y,0)=1)
    (hfold : ∀ Y ∈ V, ∀ u ∈ Metric.ball (0:ℂ) r,
      X ((y₀:ℂ)-((y₀:ℂ)-Y)*q (Y,u))=
        X Y*Complex.exp (Complex.I*u*F.inverseVariance Y)) :
    ∀ᶠ Y : ℂ in 𝓝 (y₀:ℂ), F.phase q (Y,0)=0 ∧
      deriv (fun u : ℂ => F.phase q (Y,u)) 0=0 ∧
      iteratedDeriv 2 (fun u : ℂ => F.phase q (Y,u)) 0=-1 := by
  have h0F : (0:ℂ) ∈ F.domain := by
    simpa only [ActualGaussianUnits.parameterDomain,mem_ofPred_eq,sub_self] using hVsub hcritV
  have hLa : AnalyticAt ℂ F.L 0 := F.L_analytic 0 h0F
  let T : ℂ × ℂ → ℂ × ℂ := fun v => ((y₀:ℂ)-v.1,v.2)
  let qδ : ℂ × ℂ → ℂ := fun v => q (T v)
  have hT0 : T (0,0)=((y₀:ℂ),0) := by simp only [T,sub_zero]
  have hTa : AnalyticAt ℂ T (0,0) := (analyticAt_const.sub analyticAt_fst).prod analyticAt_snd
  have hqa : AnalyticAt ℂ qδ (0,0) :=
    (hq ((y₀:ℂ),0) ⟨hcritV,Metric.mem_ball_self hr⟩).comp_of_eq hTa hT0
  have hq0 : qδ (0,0)=1 := by simpa only [qδ,hT0] using haxis y₀ hcritV
  have hreflect : Tendsto (fun δ : ℂ => (y₀:ℂ)-δ) (𝓝 0) (𝓝 (y₀:ℂ)) := by
    simpa only [sub_zero] using (show ContinuousAt (fun δ : ℂ => (y₀:ℂ)-δ) 0 by fun_prop).tendsto
  have hqaxis : ∀ᶠ δ : ℂ in 𝓝 0, qδ (δ,0)=1 := by
    filter_upwards [hreflect.eventually (hV.mem_nhds hcritV)] with δ hδ
    exact haxis _ hδ
  have hTt : Tendsto T (𝓝 ((0,0):ℂ × ℂ)) (𝓝 ((y₀:ℂ),0)) := by
    simpa only [hT0] using hTa.continuousAt.tendsto
  have hqfold : ∀ᶠ v : ℂ × ℂ in 𝓝 (0,0),
      X ((y₀:ℂ)-v.1*qδ v)=X ((y₀:ℂ)-v.1)*Complex.exp (Complex.I*v.2*v.1^2*F.L v.1) := by
    filter_upwards [hTt.eventually ((hV.prod Metric.isOpen_ball).mem_nhds
      ⟨hcritV,Metric.mem_ball_self hr⟩)] with v hv
    have hf := hfold ((y₀:ℂ)-v.1) hv.1 v.2 hv.2
    simpa only [qδ,T,ActualGaussianUnits.inverseVariance,sub_sub_cancel,mul_assoc] using hf
  have hcast : Tendsto (fun δ : ℝ => (δ:ℂ)) (𝓝 0) (𝓝 (0:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto
  have hnorm : ∀ᶠ δ : ℝ in 𝓝 0, 0 < δ →
      (δ:ℂ)^2*F.L (δ:ℂ)=((Real.sqrt (euler Psi (XR (y₀-δ))))⁻¹:ℝ) := by
    filter_upwards [hcast.eventually (F.domain_open.mem_nhds h0F),eventually_lt_nhds y₀_pos]
      with δ hδD hδlt hδ
    exact (F.normalization δ ⟨hδ,hδlt⟩ hδD).1
  have hsq := F.kernel.normalization_square F.L hLa hnorm
  have hjets := F.kernel.centeredPhase_jets F.L qδ hLa hqa hq0 hqaxis hqfold hsq
  let A : ℂ × ℂ → ℂ := F.kernel.centeredPhase F.L qδ
  have hAa : AnalyticAt ℂ A (0,0) := F.kernel.centeredPhase_analytic F.L qδ hLa hqa hq0
  have haxisT : Tendsto (fun δ : ℂ => (δ,(0:ℂ))) (𝓝 0) (𝓝 ((0,0):ℂ × ℂ)) :=
    (show ContinuousAt (fun δ : ℂ => (δ,(0:ℂ))) 0 by fun_prop).tendsto
  have hordinary : ∀ᶠ δ : ℂ in 𝓝 0, A (δ,0)=0 ∧
      deriv (fun u : ℂ => A (δ,u)) 0=0 ∧ iteratedDeriv 2 (fun u : ℂ => A (δ,u)) 0=-1 := by
    filter_upwards [hjets,haxisT.eventually hAa.eventually_analyticAt] with δ hj ha
    refine ⟨hj.1,?_,?_⟩
    · rw [←sndPartial_eq_deriv A (δ,0) ha]
      exact hj.2.1
    · have huT : Tendsto (fun u : ℂ => (δ,u)) (𝓝 0) (𝓝 (δ,(0:ℂ))) :=
        (show ContinuousAt (fun u : ℂ => (δ,u)) 0 by fun_prop).tendsto
      have he : deriv (fun u : ℂ => A (δ,u)) =ᶠ[𝓝 0]
          (fun u : ℂ => sndPartial A (δ,u)) := by
        filter_upwards [huT.eventually ha.eventually_analyticAt] with u hu
        exact (sndPartial_eq_deriv A (δ,u) hu).symm
      rw [iteratedDeriv_succ,iteratedDeriv_one,he.deriv_eq]
      rw [←sndPartial_eq_deriv (sndPartial A) (δ,0) (sndPartial_analytic A (δ,0) ha)]
      exact hj.2.2
  have hback : Tendsto (fun Y : ℂ => (y₀:ℂ)-Y) (𝓝 (y₀:ℂ)) (𝓝 (0:ℂ)) := by
    simpa only [sub_self] using (show ContinuousAt (fun Y : ℂ => (y₀:ℂ)-Y) (y₀:ℂ) by fun_prop).tendsto
  filter_upwards [hback.eventually hordinary] with Y hY
  have he : (fun u : ℂ => F.phase q (Y,u))=(fun u : ℂ => A ((y₀:ℂ)-Y,u)) := by
    funext u
    simpa only [sub_sub_cancel] using F.phase_reflect q ((y₀:ℂ)-Y) u
  exact ⟨(congrFun he 0).trans hY.1,by rw [he];exact hY.2.1,by rw [he];exact hY.2.2⟩

end WP.HigherOrder.V5
