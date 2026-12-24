import Papers.WP.Proof.Geometry.CuspOpeningEnergy

/-! The actual derivative calculation for the seam-matched opening function.
The trace is an ordinary function, log-Lipschitz and differentiable at the
two points used. No energy conclusion is included among the hypotheses. -/

noncomputable section

namespace WP.V5.CuspOpening

theorem trace_deriv_bound {y : ℝ} (hy : 0 < y) (trace : ℝ → ℝ) (M : NNReal)
    (htrace : LipschitzWith M (fun t => trace (Real.exp t)))
    (ht : DifferentiableAt ℝ trace y) : |deriv trace y| ≤ (M : ℝ) / y := by
  have ht' : HasDerivAt trace (deriv trace y) (Real.exp (Real.log y)) := by
    simpa only [Real.exp_log hy] using ht.hasDerivAt
  have hc := ht'.comp (Real.log y) (Real.hasDerivAt_exp (Real.log y))
  rw [Real.exp_log hy] at hc
  have hn := norm_deriv_le_of_lipschitz (x₀ := Real.log y) htrace
  change ‖deriv (trace ∘ Real.exp) (Real.log y)‖ ≤ (M : ℝ) at hn
  rw [hc.deriv, Real.norm_eq_abs, abs_mul, abs_of_pos hy] at hn
  exact (le_div_iff₀ hy).2 hn

theorem hasDerivAt_wedgeInterpolation_vertical {d y x : ℝ} (hd : 0 < d)
    (hy : 0 < y) (hsmall : d * y ≤ 1 / 4) (trace : ℝ → ℝ)
    (ht : DifferentiableAt ℝ trace y)
    (hts : DifferentiableAt ℝ trace (seamHeight d y)) :
    HasDerivAt (fun t => wedgeInterpolation d trace x t)
      (deriv trace y + (x * deriv (wedgeWidth d) y / (wedgeWidth d y) ^ 2) *
        (trace (seamHeight d y) - trace y) + (-x / wedgeWidth d y) *
          (deriv trace (seamHeight d y) * deriv (seamHeight d) y - deriv trace y)) y := by
  have hw := hasDerivAt_wedgeWidth hd hy.le hsmall
  have hs := hasDerivAt_seamHeight hd hy.le hsmall
  have hn : wedgeWidth d y ≠ 0 :=
    (lt_of_lt_of_le (by positivity) (wedgeWidth_bounds hd hy.le hsmall).1).ne'
  convert ht.hasDerivAt.add
    (((hasDerivAt_const y (-x)).div hw hn).mul
      ((hts.hasDerivAt.comp y hs).sub ht.hasDerivAt)) using 1
  · rfl
  · rw [← hw.deriv, ← hs.deriv]
    simp only [zero_mul, zero_sub, Pi.div_apply, Function.comp_apply, Pi.sub_apply]
    ring

theorem width_relative_deriv_bound {d y : ℝ} (hd : 0 < d) (hy : 0 < y)
    (hsmall : d * y ≤ 1 / 4) :
    deriv (wedgeWidth d) y / wedgeWidth d y ≤ 4 / y := by
  have hw := wedgeWidth_bounds hd hy.le hsmall
  have hdw := wedgeWidth_deriv_bounds hd hy.le hsmall
  have hp : 0 < wedgeWidth d y := lt_of_lt_of_le (by positivity) hw.1
  apply (div_le_div_iff₀ hp hy).2
  have h1 := mul_le_mul_of_nonneg_right hdw.2 hy.le
  nlinarith

theorem interpolation_coefficient_bounds {d y x : ℝ} (hd : 0 < d) (hy : 0 < y)
    (hsmall : d * y ≤ 1 / 4) (hx : -wedgeWidth d y ≤ x ∧ x ≤ 0) :
    |(-x / wedgeWidth d y)| ≤ 1 ∧
      |x * deriv (wedgeWidth d) y / (wedgeWidth d y) ^ 2| ≤ 4 / y := by
  have hw := wedgeWidth_bounds hd hy.le hsmall
  have hdw := wedgeWidth_deriv_bounds hd hy.le hsmall
  have hp : 0 < wedgeWidth d y := lt_of_lt_of_le (by positivity) hw.1
  have hxa : |x| ≤ wedgeWidth d y := by rw [abs_of_nonpos hx.2]; linarith [hx.1]
  constructor
  · rw [abs_div, abs_neg, abs_of_pos hp]
    exact (div_le_one hp).2 hxa
  · rw [abs_div, abs_mul, abs_of_nonneg hdw.1, abs_of_pos (sq_pos_of_pos hp)]
    calc
      |x| * deriv (wedgeWidth d) y / wedgeWidth d y ^ 2 ≤
          wedgeWidth d y * deriv (wedgeWidth d) y / wedgeWidth d y ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hxa hdw.1)
          (sq_nonneg _)
      _ = deriv (wedgeWidth d) y / wedgeWidth d y := by field_simp
      _ ≤ 4 / y := width_relative_deriv_bound hd hy hsmall

theorem wedgeInterpolation_vertical_bound {d y x : ℝ} (hd : 0 < d) (hy : 0 < y)
    (hsmall : d * y ≤ 1 / 4) (hx : -wedgeWidth d y ≤ x ∧ x ≤ 0)
    (trace : ℝ → ℝ) (M : NNReal)
    (htrace : LipschitzWith M (fun t => trace (Real.exp t)))
    (ht : DifferentiableAt ℝ trace y)
    (hts : DifferentiableAt ℝ trace (seamHeight d y)) :
    |deriv (fun t => wedgeInterpolation d trace x t) y| ≤ 7 * (M : ℝ) / y := by
  rw [(hasDerivAt_wedgeInterpolation_vertical hd hy hsmall trace ht hts).deriv]
  have hc := interpolation_coefficient_bounds hd hy hsmall hx
  have hb := trace_deriv_bound hy trace M htrace ht
  have hsh := seamHeight_bounds hd hy.le hsmall
  have hsp : 0 < seamHeight d y := lt_of_lt_of_le hy hsh.1
  have hb' : |deriv trace (seamHeight d y)| ≤ (M : ℝ) / y :=
    (trace_deriv_bound hsp trace M htrace hts).trans
      (div_le_div_of_nonneg_left M.coe_nonneg hy hsh.1)
  have hsd := seamHeight_deriv_bounds hd hy.le hsmall
  have hsabs : |deriv (seamHeight d) y| ≤ 4 := by
    rw [abs_of_nonneg hsd.1]
    exact hsd.2
  have hmismatch := trace_seam_mismatch hd hy hsmall trace M htrace
  have hsq : d ^ 2 * y ^ 2 ≤ 1 / 16 := by
    have h := (sq_le_sq₀ (by positivity : 0 ≤ d * y)
      (by positivity : (0 : ℝ) ≤ 1 / 4)).2 hsmall
    nlinarith
  have herr : |x * deriv (wedgeWidth d) y / (wedgeWidth d y) ^ 2 *
      (trace (seamHeight d y) - trace y)| ≤ (M : ℝ) / y := by
    rw [abs_mul]
    calc
      _ ≤ (4 / y) * (4 * (M : ℝ) * d ^ 2 * y ^ 2) :=
        mul_le_mul hc.2 hmismatch (abs_nonneg _) (by positivity)
      _ ≤ (M : ℝ) / y := by
        apply (le_div_iff₀ hy).2
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 16 * (M : ℝ) by positivity)]
  have hlast : |(-x / wedgeWidth d y) *
      (deriv trace (seamHeight d y) * deriv (seamHeight d) y - deriv trace y)| ≤
        5 * (M : ℝ) / y := by
    rw [abs_mul]
    calc
      _ ≤ 1 * |deriv trace (seamHeight d y) * deriv (seamHeight d) y - deriv trace y| :=
        mul_le_mul_of_nonneg_right hc.1 (abs_nonneg _)
      _ ≤ |deriv trace (seamHeight d y) * deriv (seamHeight d) y| + |deriv trace y| := by
        simpa only [one_mul] using abs_sub
          (deriv trace (seamHeight d y) * deriv (seamHeight d) y) (deriv trace y)
      _ ≤ (M : ℝ) / y * 4 + (M : ℝ) / y := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul hb' hsabs (abs_nonneg _) (by positivity)) hb
      _ = 5 * (M : ℝ) / y := by ring
  calc
    _ ≤ |deriv trace y| +
        |x * deriv (wedgeWidth d) y / wedgeWidth d y ^ 2 *
          (trace (seamHeight d y) - trace y)| +
        |(-x / wedgeWidth d y) *
          (deriv trace (seamHeight d y) * deriv (seamHeight d) y - deriv trace y)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (M : ℝ) / y + (M : ℝ) / y + 5 * (M : ℝ) / y :=
      add_le_add (add_le_add hb herr) hlast
    _ = 7 * (M : ℝ) / y := by ring

/-- The literal squared conformal gradient of the constructed function. -/
def wedgeGradientSquared (d : ℝ) (trace : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (deriv (fun s => wedgeInterpolation d trace s y) x) ^ 2 +
    (deriv (fun t => wedgeInterpolation d trace x t) y) ^ 2

theorem wedgeGradientSquared_bound {d y x : ℝ} (hd : 0 < d) (hy : 0 < y)
    (hsmall : d * y ≤ 1 / 4) (hx : -wedgeWidth d y ≤ x ∧ x ≤ 0)
    (trace : ℝ → ℝ) (M : NNReal)
    (htrace : LipschitzWith M (fun t => trace (Real.exp t)))
    (ht : DifferentiableAt ℝ trace y)
    (hts : DifferentiableAt ℝ trace (seamHeight d y)) :
    wedgeGradientSquared d trace x y ≤ 49 * (M : ℝ) ^ 2 * (d ^ 2 + 1 / y ^ 2) := by
  have hh := wedgeInterpolation_horizontal_bound (x := x) hd hy hsmall trace M htrace
  have hv := wedgeInterpolation_vertical_bound hd hy hsmall hx trace M htrace ht hts
  have hh2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hh
  have hv2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hv
  simp only [sq_abs] at hh2 hv2
  have he : (7 * (M : ℝ) / y) ^ 2 = 49 * (M : ℝ) ^ 2 * (1 / y ^ 2) := by ring
  rw [he] at hv2
  unfold wedgeGradientSquared
  nlinarith [mul_nonneg (sq_nonneg (M : ℝ)) (sq_nonneg d)]

/-- The actual cross-sectional Dirichlet energy, rather than a postulated
energy bound. The later global H¹ seam-pasting step is separate. -/
theorem wedge_cross_section_energy {d y : ℝ} (hd : 0 < d) (hy : 0 < y)
    (hsmall : d * y ≤ 1 / 4) (trace : ℝ → ℝ) (M : NNReal)
    (htrace : LipschitzWith M (fun t => trace (Real.exp t)))
    (ht : DifferentiableAt ℝ trace y)
    (hts : DifferentiableAt ℝ trace (seamHeight d y)) :
    IntervalIntegrable (fun x => wedgeGradientSquared d trace x y)
      MeasureTheory.volume (-wedgeWidth d y) 0 ∧
    (∫ x in (-wedgeWidth d y)..0, wedgeGradientSquared d trace x y) ≤
      49 * wedgeEnergyDensity d (M : ℝ) y := by
  have hc : Continuous (fun x => wedgeGradientSquared d trace x y) := by
    unfold wedgeGradientSquared
    simp_rw [(hasDerivAt_wedgeInterpolation_horizontal d y _ trace).deriv,
      (hasDerivAt_wedgeInterpolation_vertical hd hy hsmall trace ht hts).deriv]
    fun_prop
  have hi : IntervalIntegrable (fun x => wedgeGradientSquared d trace x y)
      MeasureTheory.volume (-wedgeWidth d y) 0 :=
    hc.intervalIntegrable (-wedgeWidth d y) 0
  have hw := wedgeWidth_bounds hd hy.le hsmall
  have hw0 : 0 ≤ wedgeWidth d y := le_trans (by positivity) hw.1
  refine ⟨hi, ?_⟩
  calc
    (∫ x in (-wedgeWidth d y)..0, wedgeGradientSquared d trace x y) ≤
        ∫ _x in (-wedgeWidth d y)..0,
          49 * (M : ℝ) ^ 2 * (d ^ 2 + 1 / y ^ 2) := by
      apply intervalIntegral.integral_mono_on (by linarith) hi intervalIntegrable_const
      intro x hx
      exact wedgeGradientSquared_bound hd hy hsmall hx trace M htrace ht hts
    _ = 49 * wedgeEnergyDensity d (M : ℝ) y := by
      simp only [intervalIntegral.integral_const, zero_sub, neg_neg, smul_eq_mul]
      unfold wedgeEnergyDensity
      ring

end WP.V5.CuspOpening
