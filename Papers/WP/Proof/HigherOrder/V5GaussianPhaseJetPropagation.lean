import Papers.WP.Proof.HigherOrder.V5ActualPhaseCriticalJets

set_option maxHeartbeats 2400000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

/-- Analytic identity propagates the genuine critical Gaussian jets across
the same connected parameter neighborhood. -/
lemma gaussian_phase_jets_global (V : Set ℂ) (hV : IsOpen V) (hconv : Convex ℝ V)
    (hcrit : (y₀:ℂ) ∈ V) (r : ℝ) (hr : 0 < r) (A : ℂ × ℂ → ℂ)
    (hA : AnalyticOnNhd ℂ A (V ×ˢ Metric.ball 0 r))
    (hjets : ∀ᶠ Y : ℂ in 𝓝 (y₀:ℂ), A (Y,0)=0 ∧
      deriv (fun u : ℂ => A (Y,u)) 0=0 ∧ iteratedDeriv 2 (fun u : ℂ => A (Y,u)) 0=-1) :
    ∀ Y ∈ V, A (Y,0)=0 ∧ deriv (fun u : ℂ => A (Y,u)) 0=0 ∧
      iteratedDeriv 2 (fun u : ℂ => A (Y,u)) 0=-1 := by
  have hAa (Y : ℂ) (hY : Y ∈ V) : AnalyticAt ℂ A (Y,0) :=
    hA (Y,0) ⟨hY,Metric.mem_ball_self hr⟩
  have hsecond (Y : ℂ) (hY : Y ∈ V) :
      iteratedDeriv 2 (fun u : ℂ => A (Y,u)) 0=sndPartial (sndPartial A) (Y,0) := by
    have ha := hAa Y hY
    have huT : Tendsto (fun u : ℂ => (Y,u)) (𝓝 0) (𝓝 (Y,(0:ℂ))) :=
      (show ContinuousAt (fun u : ℂ => (Y,u)) 0 by fun_prop).tendsto
    have he : deriv (fun u : ℂ => A (Y,u)) =ᶠ[𝓝 0]
        (fun u : ℂ => sndPartial A (Y,u)) := by
      filter_upwards [huT.eventually ha.eventually_analyticAt] with u hu
      exact (sndPartial_eq_deriv A (Y,u) hu).symm
    rw [iteratedDeriv_succ,iteratedDeriv_one,he.deriv_eq]
    exact (sndPartial_eq_deriv (sndPartial A) (Y,0) (sndPartial_analytic A (Y,0) ha)).symm
  have h0a : AnalyticOnNhd ℂ (fun Y : ℂ => A (Y,0)) V := by
    intro Y hY
    exact (hAa Y hY).comp (f := fun Y : ℂ => (Y,(0:ℂ))) (x := Y)
      (analyticAt_id.prod analyticAt_const)
  have h1a : AnalyticOnNhd ℂ (fun Y : ℂ => sndPartial A (Y,0)) V := by
    intro Y hY
    exact (sndPartial_analytic A (Y,0) (hAa Y hY)).comp
      (f := fun Y : ℂ => (Y,(0:ℂ))) (x := Y) (analyticAt_id.prod analyticAt_const)
  have h2a : AnalyticOnNhd ℂ (fun Y : ℂ => sndPartial (sndPartial A) (Y,0)) V := by
    intro Y hY
    exact (sndPartial_analytic (sndPartial A) (Y,0) (sndPartial_analytic A (Y,0) (hAa Y hY))).comp
      (f := fun Y : ℂ => (Y,(0:ℂ))) (x := Y) (analyticAt_id.prod analyticAt_const)
  have h0g : (fun Y : ℂ => A (Y,0)) =ᶠ[𝓝 (y₀:ℂ)] (fun _ => 0) := hjets.mono (fun _ h => h.1)
  have h1g : (fun Y : ℂ => sndPartial A (Y,0)) =ᶠ[𝓝 (y₀:ℂ)] (fun _ => 0) := by
    filter_upwards [hjets,hV.mem_nhds hcrit] with Y hj hY
    rw [sndPartial_eq_deriv A (Y,0) (hAa Y hY)]
    exact hj.2.1
  have h2g : (fun Y : ℂ => sndPartial (sndPartial A) (Y,0)) =ᶠ[𝓝 (y₀:ℂ)] (fun _ => -1) := by
    filter_upwards [hjets,hV.mem_nhds hcrit] with Y hj hY
    rw [←hsecond Y hY]
    exact hj.2.2
  have he0 := h0a.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hconv.isPreconnected hcrit h0g
  have he1 := h1a.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hconv.isPreconnected hcrit h1g
  have he2 := h2a.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hconv.isPreconnected hcrit h2g
  intro Y hY
  refine ⟨he0 hY,?_,?_⟩
  · rw [←sndPartial_eq_deriv A (Y,0) (hAa Y hY)]
    exact he1 hY
  · rw [hsecond Y hY]
    exact he2 hY

lemma actual_global_phase_jets {d : ℝ} (F : ActualGaussianUnits d)
    (V : Set ℂ) (hV : IsOpen V) (hconv : Convex ℝ V) (hcritV : (y₀:ℂ) ∈ V)
    (hVsub : V ⊆ F.parameterDomain) (r : ℝ) (hr : 0 < r) (q : ℂ × ℂ → ℂ)
    (hq : AnalyticOnNhd ℂ q (V ×ˢ Metric.ball 0 r))
    (haxis : ∀ Y ∈ V, q (Y,0)=1)
    (hfold : ∀ Y ∈ V, ∀ u ∈ Metric.ball (0:ℂ) r,
      X ((y₀:ℂ)-((y₀:ℂ)-Y)*q (Y,u))=
        X Y*Complex.exp (Complex.I*u*F.inverseVariance Y))
    (hbranch : ∀ Y ∈ V, ∀ u ∈ Metric.ball (0:ℂ) r,
      q (Y,u) ∈ Complex.slitPlane ∧
      (y₀:ℂ)-((y₀:ℂ)-Y)*q (Y,u) ∈ F.parameterDomain) :
    ∀ Y ∈ V, F.phase q (Y,0)=0 ∧ deriv (fun u : ℂ => F.phase q (Y,u)) 0=0 ∧
      iteratedDeriv 2 (fun u : ℂ => F.phase q (Y,u)) 0=-1 :=
  gaussian_phase_jets_global V hV hconv hcritV r hr (F.phase q)
    (F.phase_analytic V hVsub r q hq hbranch)
    (actual_phase_critical_jets F V hV hcritV hVsub r hr q hq haxis hfold)

end WP.HigherOrder.V5
