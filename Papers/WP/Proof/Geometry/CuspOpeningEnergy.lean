import Papers.WP.Proof.Geometry.CuspOpeningWedge

/-! Actual integrals over the opening wedge, including its ideal corner.
No H¹ extension theorem or probabilistic opening conclusion is assumed here. -/

noncomputable section

open MeasureTheory Set

namespace WP.V5.CuspOpening

/-- The one-dimensional majorant obtained by integrating the squared
coordinate gradient across the literal width of the added wedge. -/
def wedgeEnergyDensity (d M y : ℝ) : ℝ :=
  M ^ 2 * (wedgeWidth d y / y ^ 2 + d ^ 2 * wedgeWidth d y)

theorem wedgeAreaDensity_bounds {d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y)
    (hsmall : d * y ≤ 1 / 4) :
    0 ≤ wedgeWidth d y / y ^ 2 ∧ wedgeWidth d y / y ^ 2 ≤ 2 * d := by
  have hw := wedgeWidth_bounds hd hy hsmall
  constructor
  · exact div_nonneg (le_trans (by positivity) hw.1) (sq_nonneg y)
  · by_cases hy0 : y = 0
    · subst y
      simp [wedgeWidth, hd.le]
    · apply (div_le_iff₀ (sq_pos_of_ne_zero hy0)).2
      exact hw.2

theorem wedgeEnergyDensity_bounds {d M y : ℝ} (hd : 0 < d) (hy : 0 ≤ y)
    (hsmall : d * y ≤ 1 / 4) :
    0 ≤ wedgeEnergyDensity d M y ∧ wedgeEnergyDensity d M y ≤ 3 * M ^ 2 * d := by
  have hw := wedgeWidth_bounds hd hy hsmall
  have ha := wedgeAreaDensity_bounds hd hy hsmall
  have hsq : (d * y) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).2 hsmall
  have hb : d ^ 2 * wedgeWidth d y ≤ d / 8 := by
    calc
      d ^ 2 * wedgeWidth d y ≤ d ^ 2 * (2 * d * y ^ 2) :=
        mul_le_mul_of_nonneg_left hw.2 (sq_nonneg d)
      _ = 2 * d * (d * y) ^ 2 := by ring
      _ ≤ 2 * d * (1 / 4 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = d / 8 := by ring
  unfold wedgeEnergyDensity
  constructor
  · exact mul_nonneg (sq_nonneg M)
      (add_nonneg ha.1 (mul_nonneg (sq_nonneg d) (le_trans (by positivity) hw.1)))
  · nlinarith [mul_le_mul_of_nonneg_left (add_le_add ha.2 hb) (sq_nonneg M)]

theorem wedgeEnergyDensity_intervalIntegrable {d M Y : ℝ} (hd : 0 < d)
    (hY : 0 ≤ Y) (hsmall : d * Y ≤ 1 / 4) :
    IntervalIntegrable (wedgeEnergyDensity d M) volume 0 Y := by
  have hm : Measurable (wedgeEnergyDensity d M) := by
    unfold wedgeEnergyDensity wedgeWidth
    fun_prop
  apply (intervalIntegrable_const :
    IntervalIntegrable (fun _ : ℝ => 3 * M ^ 2 * d) volume 0 Y).mono_fun'
    hm.aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
  rw [uIoc_of_le hY] at hy
  have hb := wedgeEnergyDensity_bounds (M := M) hd hy.1.le
    (le_trans (mul_le_mul_of_nonneg_left hy.2 hd.le) hsmall)
  simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2

/-- The wedge-energy integral of Appendix L is finite and bounded uniformly
right down to the ideal origin. In particular no cutoff at `y = 0` is needed. -/
theorem wedgeEnergy_integral_le {d M Y : ℝ} (hd : 0 < d)
    (hY : 0 ≤ Y) (hsmall : d * Y ≤ 1 / 4) :
    (∫ y in (0 : ℝ)..Y, wedgeEnergyDensity d M y) ≤ 3 * M ^ 2 * d * Y := by
  have hi := wedgeEnergyDensity_intervalIntegrable (M := M) hd hY hsmall
  calc
    (∫ y in (0 : ℝ)..Y, wedgeEnergyDensity d M y) ≤
        ∫ _y in (0 : ℝ)..Y, 3 * M ^ 2 * d := by
      apply intervalIntegral.integral_mono_on hY hi intervalIntegrable_const
      intro y hy
      exact (wedgeEnergyDensity_bounds (M := M) hd hy.1
        (le_trans (mul_le_mul_of_nonneg_left hy.2 hd.le) hsmall)).2
    _ = 3 * M ^ 2 * d * Y := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring

/-- The actual hyperbolic area of the vertical wedge up to height `Y`. -/
theorem wedgeArea_integral_le {d Y : ℝ} (hd : 0 < d)
    (hY : 0 ≤ Y) (hsmall : d * Y ≤ 1 / 4) :
    (∫ y in (0 : ℝ)..Y, wedgeWidth d y / y ^ 2) ≤ 2 * d * Y := by
  have hm : Measurable (fun y => wedgeWidth d y / y ^ 2) := by
    unfold wedgeWidth
    fun_prop
  have hi : IntervalIntegrable (fun y => wedgeWidth d y / y ^ 2) volume 0 Y := by
    apply (intervalIntegrable_const :
      IntervalIntegrable (fun _ : ℝ => 2 * d) volume 0 Y).mono_fun'
      hm.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
    rw [uIoc_of_le hY] at hy
    have hb := wedgeAreaDensity_bounds hd hy.1.le
      (le_trans (mul_le_mul_of_nonneg_left hy.2 hd.le) hsmall)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
  calc
    (∫ y in (0 : ℝ)..Y, wedgeWidth d y / y ^ 2) ≤
        ∫ _y in (0 : ℝ)..Y, 2 * d := by
      apply intervalIntegral.integral_mono_on hY hi intervalIntegrable_const
      intro y hy
      exact (wedgeAreaDensity_bounds hd hy.1
        (le_trans (mul_le_mul_of_nonneg_left hy.2 hd.le) hsmall)).2
    _ = 2 * d * Y := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring

/-- The seam-matching interpolation used in Appendix L, with the actual
nonaffine seam height. -/
def wedgeInterpolation (d : ℝ) (trace : ℝ → ℝ) (x y : ℝ) : ℝ :=
  trace y + (-x / wedgeWidth d y) * (trace (seamHeight d y) - trace y)

theorem wedgeInterpolation_seams {d y : ℝ} (hd : 0 < d) (hy : 0 < y)
    (hsmall : d * y ≤ 1 / 4) (trace : ℝ → ℝ) :
    wedgeInterpolation d trace 0 y = trace y ∧
      wedgeInterpolation d trace (-wedgeWidth d y) y = trace (seamHeight d y) := by
  have hw : wedgeWidth d y ≠ 0 :=
    (lt_of_lt_of_le (by positivity) (wedgeWidth_bounds hd hy.le hsmall).1).ne'
  simp [wedgeInterpolation, hw]

/-- A hyperbolic Lipschitz trace is Lipschitz in logarithmic height. This
statement derives its small seam mismatch from that ordinary Lipschitz bound. -/
theorem trace_seam_mismatch {d y : ℝ} (hd : 0 < d) (hy : 0 < y)
    (hsmall : d * y ≤ 1 / 4) (trace : ℝ → ℝ) (M : NNReal)
    (htrace : LipschitzWith M (fun t => trace (Real.exp t))) :
    |trace (seamHeight d y) - trace y| ≤ 4 * (M : ℝ) * d ^ 2 * y ^ 2 := by
  have hb := seamHeight_bounds hd hy.le hsmall
  have hsp : 0 < seamHeight d y := lt_of_lt_of_le hy hb.1
  have hlo : 1 ≤ seamHeight d y / y := (le_div_iff₀ hy).2 (by simpa using hb.1)
  have hup : seamHeight d y / y ≤ 1 + 4 * d ^ 2 * y ^ 2 :=
    (div_le_iff₀ hy).2 (by nlinarith [hb.2])
  have hlog : |Real.log (seamHeight d y) - Real.log y| ≤ 4 * d ^ 2 * y ^ 2 := by
    rw [← Real.log_div hsp.ne' hy.ne', abs_of_nonneg (Real.log_nonneg hlo)]
    exact (Real.log_le_sub_one_of_pos (div_pos hsp hy)).trans (by linarith)
  calc
    |trace (seamHeight d y) - trace y| ≤
        (M : ℝ) * |Real.log (seamHeight d y) - Real.log y| := by
      simpa only [Real.exp_log hsp, Real.exp_log hy, Real.dist_eq] using
        htrace.dist_le_mul (Real.log (seamHeight d y)) (Real.log y)
    _ ≤ (M : ℝ) * (4 * d ^ 2 * y ^ 2) := mul_le_mul_of_nonneg_left hlog M.coe_nonneg
    _ = 4 * (M : ℝ) * d ^ 2 * y ^ 2 := by ring

theorem hasDerivAt_wedgeInterpolation_horizontal (d y x : ℝ) (trace : ℝ → ℝ) :
    HasDerivAt (fun s => wedgeInterpolation d trace s y)
      (-(trace (seamHeight d y) - trace y) / wedgeWidth d y) x := by
  convert (hasDerivAt_const x (trace y)).add
    (((hasDerivAt_id x).neg.div_const (wedgeWidth d y)).mul_const
      (trace (seamHeight d y) - trace y)) using 1
  · rfl
  · simp only [zero_add, neg_div]
    ring

theorem wedgeInterpolation_horizontal_bound {d y x : ℝ} (hd : 0 < d)
    (hy : 0 < y) (hsmall : d * y ≤ 1 / 4) (trace : ℝ → ℝ) (M : NNReal)
    (htrace : LipschitzWith M (fun t => trace (Real.exp t))) :
    |deriv (fun s => wedgeInterpolation d trace s y) x| ≤ 4 * (M : ℝ) * d := by
  rw [(hasDerivAt_wedgeInterpolation_horizontal d y x trace).deriv,
    abs_div, abs_neg]
  have hw := wedgeWidth_bounds hd hy.le hsmall
  have hwp : 0 < wedgeWidth d y := lt_of_lt_of_le (by positivity) hw.1
  rw [abs_of_pos hwp]
  apply (div_le_iff₀ hwp).2
  calc
    |trace (seamHeight d y) - trace y| ≤ 4 * (M : ℝ) * d ^ 2 * y ^ 2 :=
      trace_seam_mismatch hd hy hsmall trace M htrace
    _ ≤ 4 * (M : ℝ) * d * wedgeWidth d y := by
      nlinarith [mul_le_mul_of_nonneg_left hw.1 (show 0 ≤ 4 * (M : ℝ) * d by positivity)]

end WP.V5.CuspOpening
