import Papers.WP.Proof.HigherOrder.V5GaussianSourceInverse

set_option maxHeartbeats 3000000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

/-- The actual logarithmic Gaussian phase is the SAME source phase on the
entire admitted angle disk. The equality follows from actual real traces
and analytic continuation; it is not a new data field. -/
lemma actual_source_phase_trace_on_ball {d : ℝ} (F : ActualGaussianUnits d)
    (U : Set ℂ) (S : ℂ → ℂ) (hS : AnalyticOnNhd ℂ S U)
    (hUphys : ∀ x ∈ Ico (0:ℝ) xCritical, (x:ℂ) ∈ U)
    (hSphys : ∀ x ∈ Ico (0:ℝ) xCritical, S (x:ℂ)=(extractionS x:ℂ))
    (Y : ℝ) (hY : Y ∈ Ioo (0:ℝ) y₀) (hδF : ((y₀-Y:ℝ):ℂ) ∈ F.domain)
    (r : ℝ) (hr : 0 < r) (q : ℂ × ℂ → ℂ)
    (hq : AnalyticOnNhd ℂ (fun u : ℂ => q (Y,u)) (Metric.ball 0 r)) (hq0 : q (Y,0)=1)
    (hphase : AnalyticOnNhd ℂ (fun u : ℂ => F.phase q (Y,u)) (Metric.ball 0 r))
    (hfold : ∀ u ∈ Metric.ball (0:ℂ) r,
      X ((y₀:ℂ)-((y₀:ℂ)-(Y:ℂ))*q (Y,u))=
        X Y*Complex.exp (Complex.I*u*F.inverseVariance Y))
    (hzU : ∀ u ∈ Metric.ball (0:ℂ) r,
      (XR Y:ℂ)*Complex.exp (Complex.I*u*F.inverseVariance Y) ∈ U) :
    ∀ u ∈ Metric.ball (0:ℂ) r,
      F.phase q (Y,u)=
        S ((XR Y:ℂ)*Complex.exp (Complex.I*u*F.inverseVariance Y))-S (XR Y)-
          Complex.I*u*F.mean Y := by
  let z : ℂ → ℂ := fun u => (XR Y:ℂ)*Complex.exp (Complex.I*u*F.inverseVariance Y)
  let J : ℂ → ℂ := fun u => (y₀:ℂ)-((y₀:ℂ)-(Y:ℂ))*q (Y,u)
  let B : ℂ → ℂ := fun u => S (z u)-S (XR Y)-Complex.I*u*F.mean Y
  have hza (u : ℂ) : AnalyticAt ℂ z u :=
    analyticAt_const.mul (((analyticAt_const.mul analyticAt_id).mul analyticAt_const).cexp)
  have hB : AnalyticOnNhd ℂ B (Metric.ball 0 r) := by
    intro u hu
    exact (((hS (z u) (hzU u hu)).comp (f := z) (x := u) (hza u)).sub analyticAt_const).sub
      ((analyticAt_const.mul analyticAt_id).mul analyticAt_const)
  have h0 : (0:ℂ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hJa : AnalyticAt ℂ J 0 := analyticAt_const.sub (analyticAt_const.mul (hq 0 h0))
  have hJ0 : J 0=(Y:ℂ) := by dsimp only [J];rw [hq0,mul_one];ring
  have hJt : Tendsto J (𝓝 0) (𝓝 (Y:ℂ)) := by simpa only [hJ0] using hJa.continuousAt.tendsto
  have haction := actual_source_action_parameter_germ F U S hS hUphys hSphys Y hY hδF
  have hδ : (y₀:ℂ)-(Y:ℂ) ≠ 0 := by
    rw [←Complex.ofReal_sub]
    exact_mod_cast (sub_pos.mpr hY.2).ne'
  have hball : ∀ᶠ u : ℂ in 𝓝 0, u ∈ Metric.ball (0:ℂ) r := Metric.ball_mem_nhds 0 hr
  have he : (fun u : ℂ => F.phase q (Y,u)) =ᶠ[𝓝 0] B := by
    filter_upwards [hJt.eventually haction,hball] with u hu hmem
    change F.phase q (Y,u)=S (z u)-S (XR Y)-Complex.I*u*F.mean Y
    rw [actual_phase_action_difference F q Y u hδ]
    change F.actionDifference Y (J u)-Complex.I*u*F.mean Y=_
    rw [hu]
    have hf : X (J u)=z u := by simpa only [J,z,X_eq_ofReal_XR] using hfold u hmem
    rw [hf,X_eq_ofReal_XR]
  exact hphase.eqOn_of_preconnected_of_eventuallyEq hB (convex_ball (0:ℂ) r).isPreconnected h0 he

end WP.HigherOrder.V5
