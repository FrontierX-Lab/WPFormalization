import Papers.WP.Proof.Analysis.Painleve.CCH.ActualEntranceLogWeightedEnergy
import Papers.WP.Proof.Analysis.Painleve.CCH.ActualPeriodFrobeniusNormalForm

noncomputable section
namespace WP.Analysis.PainleveInitialMatching
open Set Filter Complex Metric
open WP.Analysis.PainleveEntranceEnergy WP.Analysis.PainleveLogEntrance
open WP.Analysis.PainleveActualEntry WP.Analysis.PainleveBorel
open WP.Analysis.PainleveNativeEnergy WP.Analysis.PainleveActualFrobenius
open WP.Analysis.PainleveNativeLowerContour
open scoped Topology

abbrev initialEnergy (w : ℕ → ℂ) (n : ℕ) : ℂ :=
  actualNativeEnergy .upper (windowPoint n (w n))

lemma inverse_window_scale_zero :
    Tendsto (fun n => ((windowScale n)⁻¹ : ℝ)) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp windowScale_tendsto

lemma actual_energy_zero (w : ℕ → ℂ) (hw : Tendsto w atTop (𝓝 entryCenter)) :
    Tendsto (initialEnergy w) atTop (𝓝 0) := by
  have hi := Complex.continuous_ofReal.continuousAt.tendsto.comp inverse_window_scale_zero
  have hh := (actual_window_rho_energy w hw).mul hi
  simp only [Complex.ofReal_zero, mul_zero] at hh
  apply hh.congr'
  filter_upwards [windowScale_tendsto.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply]
  rw [Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr hn.ne']

lemma actual_energy_eventually_upper (w : ℕ → ℂ) (hw : Tendsto w atTop (𝓝 entryCenter)) :
    ∀ᶠ n : ℕ in atTop, 0 < (initialEnergy w n).im := by
  filter_upwards [(actual_window_imaginary_energy w hw).eventually_const_lt
    (by norm_num : (0 : ℝ) < 24 / 5), windowScale_tendsto.eventually_gt_atTop 0]
    with n hi hρ
  exact ((mul_pos_iff.mp hi).resolve_right (fun h => (not_lt_of_ge hρ.le) h.1)).2

lemma i_energy_coefficient_upper : 0 < (I * entranceEnergyCoefficient).im := by
  simp only [Complex.I_mul_im, entranceEnergyCoefficient_re]
  norm_num

/-- Positive real scaling fixes the actual principal logarithm, with no winding choice. -/
lemma actual_energy_log_normalization (w : ℕ → ℂ) (hw : Tendsto w atTop (𝓝 entryCenter)) :
    Tendsto (fun n => log (initialEnergy w n) + (Real.log (windowScale n) : ℂ))
      atTop (𝓝 (log (I * entranceEnergyCoefficient))) := by
  have hsl : I * entranceEnergyCoefficient ∈ slitPlane := Or.inr i_energy_coefficient_upper.ne'
  have hh := (continuousAt_clog hsl).tendsto.comp (actual_window_rho_energy w hw)
  apply hh.congr'
  filter_upwards [actual_energy_eventually_upper w hw,
    windowScale_tendsto.eventually_gt_atTop 0] with n hi hρ
  have hs : initialEnergy w n ≠ 0 := by intro h; simp [h] at hi
  change log ((windowScale n : ℂ) * initialEnergy w n) = _
  rw [Complex.log_ofReal_mul hρ hs]
  exact add_comm _ _

lemma actual_energy_log_product_zero (w : ℕ → ℂ) (hw : Tendsto w atTop (𝓝 entryCenter)) :
    Tendsto (fun n => initialEnergy w n * log (initialEnergy w n)) atTop (𝓝 0) := by
  have hi := Complex.continuous_ofReal.continuousAt.tendsto.comp inverse_window_scale_zero
  have hlog : Tendsto (fun n => (Real.log (windowScale n) / windowScale n : ℝ))
      atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero, Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp windowScale_tendsto
  have hlogc := Complex.continuous_ofReal.continuousAt.tendsto.comp hlog
  have hsum := ((actual_energy_log_normalization w hw).mul hi).sub hlogc
  simp only [Complex.ofReal_zero, mul_zero, sub_self] at hsum
  have hc : Tendsto (fun n => log (initialEnergy w n) * ((windowScale n)⁻¹ : ℝ))
      atTop (𝓝 0) := by
    convert hsum using 1
    ext n
    simp only [Function.comp_apply]
    push_cast
    ring
  have hh := (actual_window_rho_energy w hw).mul hc
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [windowScale_tendsto.eventually_gt_atTop 0] with n hn
  rw [Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr hn.ne']

/-- Multiplying the real, same-J Frobenius remainder by the actual x still gives zero. -/
lemma actual_period_scaled_remainder_zero (w : ℕ → ℂ) (hw : Tendsto w atTop (𝓝 entryCenter)) :
    Tendsto (fun n => windowPoint n (w n) *
      (nativeLowerContourPeriod (initialEnergy w n) + 24 / 5 -
        initialEnergy w n / 2 * log (initialEnergy w n) -
        actualPeriodFiniteCoefficient * initialEnergy w n)) atTop (𝓝 0) := by
  obtain ⟨δ, M, hδ, _, hM, hb⟩ := actualPeriod_frobenius_remainder_bounds
  have hsmall : Tendsto (fun n => ‖initialEnergy w n‖ +
      ‖initialEnergy w n * log (initialEnergy w n)‖) atTop (𝓝 0) := by
    simpa using ((actual_energy_zero w hw).norm).add ((actual_energy_log_product_zero w hw).norm)
  have hs0 : Tendsto (fun n => ‖initialEnergy w n‖) atTop (𝓝 0) := by
    simpa using (actual_energy_zero w hw).norm
  have hboundlim := ((actual_window_scaled_energy w hw).norm.mul hsmall).const_mul M
  simp only [mul_zero] at hboundlim
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [actual_energy_eventually_upper w hw,
    hs0.eventually_lt_const hδ,
    hboundlim.eventually_lt_const hε] with n hi hn hεn
  rw [dist_zero_right, norm_mul]
  calc
    _ ≤ ‖windowPoint n (w n)‖ *
        (M * ‖initialEnergy w n‖ ^ 2 * (1 + ‖log (initialEnergy w n)‖)) := by
      gcongr
      exact (hb _ hi (by simpa using hn)).2
    _ = M * (‖windowPoint n (w n) * initialEnergy w n‖ *
        (‖initialEnergy w n‖ + ‖initialEnergy w n * log (initialEnergy w n)‖)) := by
      rw [norm_mul, norm_mul]
      ring
    _ < ε := hεn

/-- The weak initial expansion for the SAME actual J and actual h=-4 sequence. -/
theorem actual_initial_period_weak_expansion (w : ℕ → ℂ) (hw : Tendsto w atTop (𝓝 entryCenter))
    (hroot : ∀ᶠ n : ℕ in atTop, actualNativeSolution .upper (windowPoint n (w n)) = -4) :
    Tendsto (fun n => windowPoint n (w n) * nativeLowerContourPeriod (initialEnergy w n) +
      (24 / 5 : ℂ) * windowPoint n (w n) +
      entranceEnergyCoefficient / 2 * (Real.log (windowScale n) : ℂ)) atTop
      (𝓝 (entranceEnergyCoefficient / 2 * log (I * entranceEnergyCoefficient) +
        actualPeriodFiniteCoefficient * entranceEnergyCoefficient)) := by
  have he := (actual_window_scaled_energy w hw).sub_const entranceEnergyCoefficient
  simp only [sub_self] at he
  have hweighted := actual_root_log_weighted_scaled_energy w hw hroot
  have heLog := (he.mul (actual_energy_log_normalization w hw)).sub hweighted
  simp only [zero_mul, sub_self] at heLog
  have heLog' : Tendsto (fun n =>
      (windowPoint n (w n) * initialEnergy w n - entranceEnergyCoefficient) *
        log (initialEnergy w n)) atTop (𝓝 0) := by
    convert heLog using 1
    ext n
    ring
  have hsum := (((actual_period_scaled_remainder_zero w hw).add (heLog'.div_const 2)).add
    ((actual_energy_log_normalization w hw).const_mul (entranceEnergyCoefficient / 2))).add
      ((actual_window_scaled_energy w hw).const_mul actualPeriodFiniteCoefficient)
  convert hsum using 1
  · ext n
    ring
  · simp

end WP.Analysis.PainleveInitialMatching
