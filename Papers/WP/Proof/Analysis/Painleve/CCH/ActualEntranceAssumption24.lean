import Papers.WP.Proof.Analysis.Painleve.CCH.ActualWindowEnergyTransport

/-! Scaled actual entrance energy and every original Assumption (24)
inequality. The quantitative remainder in (168) is not asserted. -/
noncomputable section
namespace WP.Analysis.PainleveEntranceEnergy
open Set Filter Complex Metric
open WP.Analysis.PainleveLogEntrance WP.Analysis.PainleveActualEntry
open WP.Analysis.PainleveBorel WP.Analysis.PainleveNativeEnergy
open WP.Analysis.PainleveEntranceSequence
open scoped Topology

lemma entranceEnergyCoefficient_re : entranceEnergyCoefficient.re = 24 / 5 := by
  norm_num [entranceEnergyCoefficient]

lemma entranceEnergyCoefficient_norm : ‖entranceEnergyCoefficient‖ = 16 * Real.sqrt 3 / 5 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hh : ‖entranceEnergyCoefficient‖ ^ 2 = 768 / 25 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, entranceEnergyCoefficient]
    nlinarith
  nlinarith [norm_nonneg entranceEnergyCoefficient, Real.sqrt_nonneg 3]

lemma entranceEnergyCoefficient_norm_bounds :
    1 < ‖entranceEnergyCoefficient‖ ∧ ‖entranceEnergyCoefficient‖ < 10 := by
  rw [entranceEnergyCoefficient_norm]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg 3]

lemma moving_window_coordinate_scale (w : ℕ → ℂ) (hw : Tendsto w atTop (𝓝 entryCenter)) :
    Tendsto (fun n => windowPoint n (w n) / (windowScale n : ℂ)) atTop (𝓝 (-I)) := by
  have hclosed : ∀ᶠ n : ℕ in atTop, w n ∈ closedBall entryCenter 1 :=
    ((Metric.tendsto_nhds.mp hw) 1 (by norm_num)).mono
      (fun n hn => mem_closedBall.mpr hn.le)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := window_normalized_direction 1 ε (by norm_num) hε
  filter_upwards [hclosed, moving_window_start_geometry w hw, eventually_ge_atTop N]
    with n hω hg hn
  obtain ⟨t, _, _, _, hL, _⟩ := hg
  have hh := (hN n hn (w n) hω (windowLength n (w n)) ⟨hL, le_rfl⟩).2.1
  rw [window_endpoint] at hh
  simpa only [dist_eq_norm, sub_neg_eq_add] using hh

lemma moving_window_nonzero (w : ℕ → ℂ) (hw : Tendsto w atTop (𝓝 entryCenter)) :
    ∀ᶠ n : ℕ in atTop, windowPoint n (w n) ≠ 0 ∧ (windowPoint n (w n)).im < 0 ∧
      windowScale n / 2 ≤ ‖windowPoint n (w n)‖ := by
  filter_upwards [moving_window_start_geometry w hw] with n hg
  obtain ⟨t, ht, hstart, htrho, _, _, _, _⟩ := hg
  have him : (windowPoint n (w n)).im = -t := by
    rw [← window_endpoint, hstart]
    simp
  have hnorm := Complex.abs_im_le_norm (windowPoint n (w n))
  rw [him, abs_neg, abs_of_pos ht] at hnorm
  refine ⟨?_, by rw [him]; linarith, htrho.trans hnorm⟩
  intro hzero
  rw [hzero] at hnorm
  simp only [norm_zero] at hnorm
  linarith

lemma actual_window_rho_energy (w : ℕ → ℂ) (hw : Tendsto w atTop (𝓝 entryCenter)) :
    Tendsto (fun n => (windowScale n : ℂ) *
      actualNativeEnergy .upper (windowPoint n (w n)))
        atTop (𝓝 (I * entranceEnergyCoefficient)) := by
  have hh := (actual_window_scaled_energy w hw).div (moving_window_coordinate_scale w hw)
    (by simp : (-I : ℂ) ≠ 0)
  have heq : ∀ᶠ n : ℕ in atTop,
      (windowPoint n (w n) * actualNativeEnergy .upper (windowPoint n (w n))) /
          (windowPoint n (w n) / (windowScale n : ℂ)) =
        (windowScale n : ℂ) * actualNativeEnergy .upper (windowPoint n (w n)) := by
    filter_upwards [moving_window_nonzero w hw, windowScale_tendsto.eventually_gt_atTop 0]
      with n hn hρ
    have hρc : (windowScale n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    field_simp [hn.1, hρc]
  have hval : entranceEnergyCoefficient / (-I) = I * entranceEnergyCoefficient := by
    simp [div_eq_mul_inv, mul_comm]
  simpa only [hval] using hh.congr' heq

lemma actual_window_imaginary_energy (w : ℕ → ℂ) (hw : Tendsto w atTop (𝓝 entryCenter)) :
    Tendsto (fun n => windowScale n *
      (actualNativeEnergy .upper (windowPoint n (w n))).im) atTop (𝓝 (24 / 5)) := by
  have hh := Complex.continuous_im.continuousAt.tendsto.comp (actual_window_rho_energy w hw)
  simpa only [Function.comp_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.I_re, Complex.I_im, one_mul, zero_add,
    entranceEnergyCoefficient_re] using hh

lemma moving_window_real_log_bound (w : ℕ → ℂ) (hw : Tendsto w atTop (𝓝 entryCenter)) :
    ∀ᶠ n : ℕ in atTop, |(windowPoint n (w n)).re| < Real.log ‖windowPoint n (w n)‖ := by
  let M := ‖entryCenter‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hclosed : ∀ᶠ n : ℕ in atTop, w n ∈ closedBall entryCenter 1 :=
    ((Metric.tendsto_nhds.mp hw) 1 (by norm_num)).mono
      (fun n hn => mem_closedBall.mpr hn.le)
  have hlog := Real.tendsto_log_atTop.comp windowScale_tendsto
  filter_upwards [hclosed, moving_window_nonzero w hw,
    windowScale_tendsto.eventually_gt_atTop 0,
    hlog.eventually_ge_atTop (2 * (M + Real.log 2 + 1))] with n hω hn hρ hlarge
  dsimp only [Function.comp_def] at hlarge
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogρ : 0 ≤ Real.log (windowScale n) := by linarith
  have hwr : |(w n).re| ≤ M := (Complex.abs_re_le_norm _).trans (window_closedBall_norm hω)
  have hxr : (windowPoint n (w n)).re = -Real.log (windowScale n) / 2 + (w n).re := by
    simp [windowPoint, windowScale]
    ring
  calc
    _ = |-Real.log (windowScale n) / 2 + (w n).re| := by rw [hxr]
    _ ≤ |-Real.log (windowScale n) / 2| + |(w n).re| := abs_add_le _ _
    _ ≤ Real.log (windowScale n) / 2 + M := by rw [abs_of_nonpos (by linarith)]; linarith
    _ < Real.log (windowScale n) - Real.log 2 := by linarith
    _ = Real.log (windowScale n / 2) := by rw [Real.log_div hρ.ne' (by norm_num)]
    _ ≤ Real.log ‖windowPoint n (w n)‖ := Real.log_le_log (by positivity) hn.2.2

/-- The original actual entrance sequence satisfies every inequality of
Assumption (24) eventually. Its original index and finite fallback are retained.
This gives the leading scaled-energy limit, not the remainder asserted in (168). -/
theorem exists_actual_entrance_assumption24 :
    ∃ w x : ℕ → ℂ, ∃ N₀ : ℕ,
      (∀ n : ℕ, x n = windowPoint n (w n)) ∧
      (∀ n : ℕ, n < N₀ → w n = entryCenter) ∧
      (∀ n : ℕ, N₀ ≤ n →
        AnalyticAt ℂ (actualNativeSolution .upper) (x n) ∧ actualNativeSolution .upper (x n) = -4) ∧
      Tendsto w atTop (𝓝 entryCenter) ∧
      Tendsto (fun n => deriv (actualNativeSolution .upper) (x n)) atTop (𝓝 entranceSlope) ∧
      Tendsto (fun n => ‖x n‖) atTop atTop ∧
      Tendsto (fun n => x n * actualNativeEnergy .upper (x n))
        atTop (𝓝 entranceEnergyCoefficient) ∧
      Tendsto (fun n => windowScale n * (actualNativeEnergy .upper (x n)).im)
        atTop (𝓝 (24 / 5)) ∧
      (∀ m : ℝ, 0 < m → ∃ N₁ : ℕ, N₀ ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n →
        m < ‖x n‖ ∧ (x n).im < 0 ∧ |(x n).re| < Real.log ‖x n‖ ∧
        0 < (actualNativeEnergy .upper (x n)).im ∧
        1 < ‖x n * actualNativeEnergy .upper (x n)‖ ∧
        ‖x n * actualNativeEnergy .upper (x n)‖ < 10 ∧ actualNativeSolution .upper (x n) = -4) := by
  obtain ⟨w, x, N₀, hx, hfallback, hroot, hw, hd, hnorm, _, _⟩ :=
    exists_actual_native_entrance_sequence
  have hxeq : x = (fun n => windowPoint n (w n)) := funext hx
  subst x
  have he := actual_window_scaled_energy w hw
  have him := actual_window_imaginary_energy w hw
  have hpos : ∀ᶠ n : ℕ in atTop,
      0 < (actualNativeEnergy .upper (windowPoint n (w n))).im := by
    filter_upwards [him.eventually_const_lt (by norm_num : (0 : ℝ) < 24 / 5),
      windowScale_tendsto.eventually_gt_atTop 0] with n hn hρ
    exact (mul_pos_iff_of_pos_left hρ).mp hn
  have hlow := he.norm.eventually_const_lt entranceEnergyCoefficient_norm_bounds.1
  have hhigh := he.norm.eventually_lt_const entranceEnergyCoefficient_norm_bounds.2
  refine ⟨w, (fun n => windowPoint n (w n)), N₀, (fun _ => rfl), hfallback, hroot,
    hw, hd, hnorm, he, him, ?_⟩
  intro m _hm
  have hall : ∀ᶠ n : ℕ in atTop,
      m < ‖windowPoint n (w n)‖ ∧ (windowPoint n (w n)).im < 0 ∧
      |(windowPoint n (w n)).re| < Real.log ‖windowPoint n (w n)‖ ∧
      0 < (actualNativeEnergy .upper (windowPoint n (w n))).im ∧
      1 < ‖windowPoint n (w n) * actualNativeEnergy .upper (windowPoint n (w n))‖ ∧
      ‖windowPoint n (w n) * actualNativeEnergy .upper (windowPoint n (w n))‖ < 10 ∧
      actualNativeSolution .upper (windowPoint n (w n)) = -4 := by
    filter_upwards [hnorm.eventually_gt_atTop m, moving_window_nonzero w hw,
      moving_window_real_log_bound w hw, hpos, hlow, hhigh, eventually_ge_atTop N₀]
      with n hnm hn hreal hs hl hh hn₀
    exact ⟨hnm, hn.2.1, hreal, hs, hl, hh, (hroot n hn₀).2⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hall
  exact ⟨max N₀ N₁, le_max_left _ _, fun n hn => hN₁ n ((le_max_right _ _).trans hn)⟩

end WP.Analysis.PainleveEntranceEnergy
