import Papers.WP.Proof.Analysis.Painleve.CCH.NativeLowerImaginaryReciprocalBound
import Papers.WP.Proof.Analysis.Painleve.CCH.NativeSmallCirclePicardFuchs

/-! The small actual period vanishes to first order on the imaginary ray.
The genuine reciprocal bound forces the other derivative product to vanish. -/
noncomputable section
namespace WP.Analysis.PainleveNativePeriodBasis
open Complex Set Filter MeasureTheory Asymptotics
open PainleveNativeLowerContour PainleveNativeSmallCircle
open scoped Topology

lemma nativeImaginaryEnergy_tendsto_zero :
    Tendsto (fun t : ℝ => (t : ℂ) * I) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
  (tendsto_nhdsWithin_iff.mp lowerContour_imaginary_energy_tendsto_zero).1

theorem nativeSmallPeriod_imaginary_bigO :
    (fun t : ℝ => nativeSmallCirclePeriod ((t : ℂ) * I)) =O[𝓝[>] (0 : ℝ)]
      (fun t : ℝ => t) := by
  have hk : nativeSmallCirclePeriod =O[𝓝 (0 : ℂ)] (fun z : ℂ => z) := by
    simpa only [nativeSmallCirclePeriod_zero, sub_zero] using
      nativeSmallCirclePeriod_zero_hasDerivAt.isBigO_sub
  have hh := hk.comp_tendsto nativeImaginaryEnergy_tendsto_zero
  obtain ⟨C,hC⟩ := hh.bound
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [hC] with t ht
  simpa only [Function.comp_apply, norm_mul, norm_I, mul_one, Complex.norm_real] using ht

theorem nativeSmallPeriod_deriv_imaginary_limit :
    Tendsto (fun t : ℝ => deriv nativeSmallCirclePeriod ((t : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 ((Real.pi : ℂ) * I)) := by
  have ha := nativeSmallCirclePeriod_analytic 0 smallCircleDomain_zero
  have hh := ha.deriv.continuousAt.tendsto.comp nativeImaginaryEnergy_tendsto_zero
  simpa only [Function.comp_def, nativeSmallCirclePeriod_zero_deriv] using hh

/-- Actual L bound and actual K=O(t), not a product-limit premise. -/
theorem nativePeriod_deriv_times_small_imaginary_limit :
    Tendsto (fun t : ℝ => deriv nativeLowerContourPeriod ((t : ℂ) * I) *
      nativeSmallCirclePeriod ((t : ℂ) * I)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨C,hC,hCb⟩ := nativeSmallPeriod_imaginary_bigO.exists_pos
  let D : ℝ := (5 * Real.pi / 2) * Real.sqrt 6
  have hb : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ),
      ‖deriv nativeLowerContourPeriod ((t : ℂ) * I) *
        nativeSmallCirclePeriod ((t : ℂ) * I)‖ ≤ (C / 2) * (5 * Real.sqrt t + D * t) := by
    filter_upwards [hCb.bound, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 6 by norm_num)] with t hk ht
    have hK : ‖nativeSmallCirclePeriod ((t : ℂ) * I)‖ ≤ C * t := by
      simpa only [Real.norm_eq_abs, abs_of_pos ht.1] using hk
    have hJ := nativeLowerContourPeriod_deriv_imaginary_bound ht.1 ht.2
    calc
      _ = ‖deriv nativeLowerContourPeriod ((t : ℂ) * I)‖ *
          ‖nativeSmallCirclePeriod ((t : ℂ) * I)‖ := norm_mul _ _
      _ ≤ ((5 / Real.sqrt t + D) / 2) * (C * t) :=
        mul_le_mul hJ hK (norm_nonneg _) (by dsimp [D]; positivity)
      _ = (C / 2) * (5 * (t / Real.sqrt t) + D * t) := by ring
      _ = _ := by rw [Real.div_sqrt]
  have hc : Continuous (fun t : ℝ => (C / 2) * (5 * Real.sqrt t + D * t)) := by fun_prop
  have hl : Tendsto (fun t : ℝ => (C / 2) * (5 * Real.sqrt t + D * t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero, add_zero] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact squeeze_zero_norm' hb hl

end WP.Analysis.PainleveNativePeriodBasis
