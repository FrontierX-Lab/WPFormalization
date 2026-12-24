import Papers.WP.Proof.Analysis.Painleve.CCH.NativeLowerContourZeroArc

/-! The actual two-piece boundary constant, obtained by the two genuine
primitive computations. No paper-cycle identification follows from this value. -/
noncomputable section
namespace WP.Analysis.PainleveNativeLowerContour
open Complex Set Filter MeasureTheory
open scoped Topology

/-- Calculation on the old actual zero-energy line/arc definitions. -/
theorem nativeLowerContourPeriod_zero_value : nativeLowerContourPeriod 0 = (-24 / 5 : ℂ) := by
  unfold nativeLowerContourPeriod
  rw [lowerLine_zero_integral_endpoints, lowerArc_zero_integral_endpoints,
    lowerArcZeroPrimitive_join, lowerArcZeroPrimitive_base, lowerRealPrimitive_zero]
  ring

/-- Full upper small-domain limit of the same old actual period. -/
theorem nativeLowerContourPeriod_zero_limit_value :
    Tendsto nativeLowerContourPeriod (𝓝[lowerContourDomain] (0 : ℂ)) (𝓝 (-24 / 5 : ℂ)) := by
  have hh := nativeLowerContourPeriod_zero_limit
  rwa [nativeLowerContourPeriod_zero_value] at hh

lemma lowerContour_imaginary_energy_tendsto_zero :
    Tendsto (fun x : ℝ => (x : ℂ) * I) (𝓝[>] (0 : ℝ))
      (𝓝[lowerContourDomain] (0 : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hh : Continuous (fun x : ℝ => (x : ℂ) * I) := by fun_prop
    simpa only [Complex.ofReal_zero, zero_mul] using
      (hh.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 6 by norm_num)] with x hx
    change 0 < x ∧ x < 1 / 6 at hx
    change 0 < ((x : ℂ) * I).im ∧ ‖(x : ℂ) * I‖ < 1 / 6
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, norm_mul, norm_I,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1] using hx

theorem nativeLowerContourPeriod_imaginary_zero_limit_value :
    Tendsto (fun x : ℝ => nativeLowerContourPeriod ((x : ℂ) * I)) (𝓝[>] (0 : ℝ))
      (𝓝 (-24 / 5 : ℂ)) :=
  nativeLowerContourPeriod_zero_limit_value.comp lowerContour_imaginary_energy_tendsto_zero

end WP.Analysis.PainleveNativeLowerContour
