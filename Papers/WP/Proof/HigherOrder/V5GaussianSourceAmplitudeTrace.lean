import Papers.WP.Proof.HigherOrder.V5GaussianSourceAmplitudeGerm

set_option maxHeartbeats 3000000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

lemma actual_amplitude_ratio_as_difference {d : ℝ} (F : ActualGaussianUnits d)
    (Q : ℂ → ℂ) (p : ℕ) (q : ℂ × ℂ → ℂ) (Y u : ℂ) (hδ : (y₀:ℂ)-Y ≠ 0) :
    F.amplitudeRatio Q p q (Y,u)=
      F.amplitudeDifference Q p Y ((y₀:ℂ)-((y₀:ℂ)-Y)*q (Y,u)) := by
  have hquot : ((y₀:ℂ)-((y₀:ℂ)-((y₀:ℂ)-Y)*q (Y,u)))/((y₀:ℂ)-Y)=q (Y,u) := by
    rw [sub_sub_cancel,mul_div_cancel_left₀ _ hδ]
  dsimp only [ActualGaussianUnits.amplitudeRatio,ActualGaussianUnits.amplitudeDifference]
  rw [hquot,sub_sub_cancel]

/-- The literal actual amplitude ratio equals Bc(tilt)/Bc(x) for the SAME
ordinary source on the full common angle disk. No amplitude identification
is introduced as a target premise. -/
lemma actual_source_amplitude_trace_on_ball (a : ℝ) (ha : 0 < a)
    (F : ActualGaussianUnits (y₀-a)) (D : Set ℂ) (Q : ℂ → ℂ)
    (hD : ∀ δ ∈ Icc (0:ℝ) y₀, (δ:ℂ) ∈ D) (hQ : AnalyticOnNhd ℂ Q D)
    (hQ0 : Q 0=1) (hQphys : ∀ δ ∈ Icc (0:ℝ) y₀, Q (δ:ℂ)=(Theta (y₀-δ):ℂ))
    (p : ℕ) (U : Set ℂ) (Bc : ℂ → ℂ) (hBc : AnalyticOnNhd ℂ Bc U)
    (hUphys : ∀ x ∈ Ico (0:ℝ) xCritical, (x:ℂ) ∈ U)
    (hBcphys : ∀ x ∈ Ico (0:ℝ) xCritical, Bc (x:ℂ)=(extractionB p x:ℂ))
    (Y : ℝ) (hY : Y ∈ Ico a y₀) (r : ℝ) (hr : 0 < r) (q : ℂ × ℂ → ℂ)
    (hq : AnalyticOnNhd ℂ (fun u : ℂ => q (Y,u)) (Metric.ball 0 r)) (hq0 : q (Y,0)=1)
    (hamp : AnalyticOnNhd ℂ (fun u : ℂ => F.amplitudeRatio Q p q (Y,u)) (Metric.ball 0 r))
    (hfold : ∀ u ∈ Metric.ball (0:ℂ) r,
      X ((y₀:ℂ)-((y₀:ℂ)-(Y:ℂ))*q (Y,u))=
        X Y*Complex.exp (Complex.I*u*F.inverseVariance Y))
    (hzU : ∀ u ∈ Metric.ball (0:ℂ) r,
      (XR Y:ℂ)*Complex.exp (Complex.I*u*F.inverseVariance Y) ∈ U) :
    ∀ u ∈ Metric.ball (0:ℂ) r,
      F.amplitudeRatio Q p q (Y,u)=
        Bc ((XR Y:ℂ)*Complex.exp (Complex.I*u*F.inverseVariance Y))/Bc (XR Y) := by
  let z : ℂ → ℂ := fun u => (XR Y:ℂ)*Complex.exp (Complex.I*u*F.inverseVariance Y)
  let J : ℂ → ℂ := fun u => (y₀:ℂ)-((y₀:ℂ)-(Y:ℂ))*q (Y,u)
  let B : ℂ → ℂ := fun u => Bc (z u)/Bc (XR Y)
  have hza (u : ℂ) : AnalyticAt ℂ z u :=
    analyticAt_const.mul (((analyticAt_const.mul analyticAt_id).mul analyticAt_const).cexp)
  have hB : AnalyticOnNhd ℂ B (Metric.ball 0 r) :=
    fun u hu => ((hBc (z u) (hzU u hu)).comp (f := z) (x := u) (hza u)).div_const
  have h0 : (0:ℂ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hJa : AnalyticAt ℂ J 0 := analyticAt_const.sub (analyticAt_const.mul (hq 0 h0))
  have hJ0 : J 0=(Y:ℂ) := by dsimp only [J];rw [hq0,mul_one];ring
  have hJt : Tendsto J (𝓝 0) (𝓝 (Y:ℂ)) := by simpa only [hJ0] using hJa.continuousAt.tendsto
  have hAmp := actual_source_amplitude_parameter_germ a ha F D Q hD hQ hQ0 hQphys p
    U Bc hBc hUphys hBcphys Y hY
  have hδ : (y₀:ℂ)-(Y:ℂ) ≠ 0 := by
    rw [←Complex.ofReal_sub]
    exact_mod_cast (sub_pos.mpr hY.2).ne'
  have hball : ∀ᶠ u : ℂ in 𝓝 0, u ∈ Metric.ball (0:ℂ) r := Metric.ball_mem_nhds 0 hr
  have he : (fun u : ℂ => F.amplitudeRatio Q p q (Y,u)) =ᶠ[𝓝 0] B := by
    filter_upwards [hJt.eventually hAmp,hball] with u hu hmem
    change F.amplitudeRatio Q p q (Y,u)=Bc (z u)/Bc (XR Y)
    rw [actual_amplitude_ratio_as_difference F Q p q Y u hδ]
    change F.amplitudeDifference Q p Y (J u)=_
    rw [hu]
    have hf : X (J u)=z u := by simpa only [J,z,X_eq_ofReal_XR] using hfold u hmem
    rw [hf,X_eq_ofReal_XR]
  exact hamp.eqOn_of_preconnected_of_eventuallyEq hB (convex_ball (0:ℂ) r).isPreconnected h0 he

end WP.HigherOrder.V5
