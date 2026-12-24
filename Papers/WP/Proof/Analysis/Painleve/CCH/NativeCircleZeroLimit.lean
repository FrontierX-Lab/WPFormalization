import Papers.WP.Proof.Analysis.Painleve.CCH.NativeCircleZeroBoundary

/-! Dominated convergence for the actual circle period to its actual
zero-energy boundary integral. No boundary-period value is assumed. -/
noncomputable section
namespace WP.Analysis.PainleveNativeCircle
open Complex Set Filter MeasureTheory PainleveNativeElliptic
open scoped Topology

lemma nativeCirclePeriod_zero_integrable :
    IntervalIntegrable (fun t : ℝ => circleLiftRoot 0 (t : ℂ) *
      circleVelocity (t : ℂ)) volume 0 1 :=
  (circleLiftRoot_zero_real_continuous.mul circleVelocity_real_continuous).intervalIntegrable 0 1

/-- The limit uses the original actual period on the entire original domain. -/
theorem nativeCirclePeriod_zero_limit :
    Tendsto nativeCirclePeriod (𝓝[circleParameterDomain] (0 : ℂ))
      (𝓝 (∫ t : ℝ in (0 : ℝ)..1,
        circleLiftRoot 0 (t : ℂ) * circleVelocity (t : ℂ))) := by
  unfold nativeCirclePeriod
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ => 28 * Real.pi)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      (nativeCirclePeriod_integrable hs).1.aestronglyMeasurable
  · have hn : ∀ᶠ s in 𝓝[circleParameterDomain] (0 : ℂ), ‖s‖ < 1 :=
      (Metric.eventually_nhds_iff.mpr ⟨1, by norm_num, fun s hs => by
        simpa only [dist_zero_right] using hs⟩).filter_mono nhdsWithin_le_nhds
    filter_upwards [hn] with s hs
    exact Filter.Eventually.of_forall fun t _ => circlePeriod_integrand_bound hs.le t
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun t _ =>
      ((circleLiftRoot_zero_parameter_continuous t).mul continuousAt_const).tendsto.mono_left
        nhdsWithin_le_nhds

lemma circle_real_energy_tendsto_zero :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] (0 : ℝ))
      (𝓝[circleParameterDomain] (0 : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT (show (-1 / 6 : ℝ) < 0 by norm_num)] with x hx
    change (x : ℂ).re < 0 ∧ ‖(x : ℂ)‖ < 1 / 6
    simp only [Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx.2]
    exact ⟨hx.2, by linarith [hx.1]⟩

theorem nativeCirclePeriod_negative_real_zero_limit :
    Tendsto (fun x : ℝ => nativeCirclePeriod (x : ℂ)) (𝓝[<] (0 : ℝ))
      (𝓝 (∫ t : ℝ in (0 : ℝ)..1,
        circleLiftRoot 0 (t : ℂ) * circleVelocity (t : ℂ))) :=
  nativeCirclePeriod_zero_limit.comp circle_real_energy_tendsto_zero

end WP.Analysis.PainleveNativeCircle
