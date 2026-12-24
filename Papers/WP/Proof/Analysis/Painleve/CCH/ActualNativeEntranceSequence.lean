import Papers.WP.Proof.Analysis.Painleve.CCH.ActualEntranceTransversality
import Papers.WP.Proof.Analysis.Painleve.CCH.ComplexDiskContractiveZero
import Papers.WP.Proof.Analysis.Painleve.CCH.ActualLogWindowBudget
import Papers.WP.Proof.Analysis.Painleve.CCH.NativeACQEnergy

/-! A single genuine leading entrance sequence of the original actual
upper solution, with the original unshifted integer window index. -/
noncomputable section
namespace WP.Analysis.PainleveEntranceSequence
open Set Filter Complex Metric
open WP.Analysis.PainleveLogEntrance WP.Analysis.PainleveActualEntry
open WP.Analysis.PainleveBorel WP.Analysis.PainleveNativeEnergy
open scoped Topology

lemma actual_window_native_regular (n : ℕ) (w : ℂ)
    (ha : AnalyticAt ℂ (fun v => actualNativeSolution .upper (windowPoint n v)) w) :
    AnalyticAt ℂ (actualNativeSolution .upper) (windowPoint n w) := by
  have hX : AnalyticAt ℂ (windowPoint n) w := by unfold windowPoint; fun_prop
  have hd : deriv (windowPoint n) w ≠ 0 := by
    rw [(windowPoint_hasDerivAt n w).deriv]
    exact one_ne_zero
  exact (analyticAt_comp_iff_of_deriv_ne_zero hX hd).mp ha

/-- All generic zero-theorem inputs are supplied on one fixed smaller
actual disk by the proved window theorem and the literal profile geometry. -/
theorem actual_transverse_window :
    ∃ r : ℝ, 0 < r ∧
      (∀ w ∈ closedBall entryCenter r,
        ‖windowProfileJet w - entranceSlope‖ ≤ ‖entranceSlope‖ / 4) ∧
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        AnalyticOnNhd ℂ (fun w => actualNativeSolution .upper (windowPoint n w))
          (closedBall entryCenter r)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ w ∈ closedBall entryCenter r,
          ‖actualNativeSolution .upper (windowPoint n w) - windowProfile w‖ < ε ∧
          ‖deriv (actualNativeSolution .upper) (windowPoint n w) - windowProfileJet w‖ < ε) := by
  obtain ⟨δ, hδ, _, hana, hjet⟩ := actual_upper_window_uniform_jet
  obtain ⟨r, hr, hrδ, htrans⟩ := fixed_transverse_disk δ hδ
  have hsub := closedBall_subset_closedBall (x := entryCenter) hrδ
  refine ⟨r, hr, htrans, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := hana
    exact ⟨N, fun n hn => (hN n hn).mono hsub⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := hjet ε hε
    exact ⟨N, fun n hn w hw => hN n hn w (hsub hw)⟩

/-- One root sequence in one fixed disk. The finite fallback preserves the
original integer index; no replacement n ↦ n+N changes its phase. -/
theorem exists_actual_entrance_parameters :
    ∃ w : ℕ → ℂ, ∃ N : ℕ,
      (∀ n : ℕ, n < N → w n = entryCenter) ∧
      (∀ n : ℕ, N ≤ n →
        AnalyticAt ℂ (actualNativeSolution .upper) (windowPoint n (w n)) ∧
          actualNativeSolution .upper (windowPoint n (w n)) = -4) ∧
      Tendsto w atTop (𝓝 entryCenter) ∧
      Tendsto (fun n => deriv (actualNativeSolution .upper) (windowPoint n (w n)))
        atTop (𝓝 entranceSlope) := by
  obtain ⟨r, hr, htrans, ⟨N₀, hana⟩, hjet⟩ := actual_transverse_window
  have hcp : 0 < ‖entranceSlope‖ := norm_pos_iff.mpr entranceSlope_ne_zero
  let ε := min (‖entranceSlope‖ / 4) (r * ‖entranceSlope‖ / 2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨N₁, hN₁⟩ := hjet ε hε
  let N := max N₀ N₁
  have ha (n : ℕ) (hn : N ≤ n) := hana n ((le_max_left _ _).trans hn)
  have hb (n : ℕ) (hn : N ≤ n) := hN₁ n ((le_max_right _ _).trans hn)
  have hroot (n : ℕ) (hn : N ≤ n) :
      ∃ w ∈ closedBall entryCenter r,
        actualNativeSolution .upper (windowPoint n w) = -4 ∧
          ‖w - entryCenter‖ ≤ (2 / ‖entranceSlope‖) *
            ‖actualNativeSolution .upper (windowPoint n entryCenter) - (-4)‖ := by
    apply contractive_disk_zero (fun w => actualNativeSolution .upper (windowPoint n w))
      entryCenter (-4) entranceSlope r entranceSlope_ne_zero hr (ha n hn)
    · intro w hw
      have hreg := actual_window_native_regular n w (ha n hn w hw)
      rw [actual_window_composed_derivative n w hreg]
      have hh := norm_add_le
        (deriv (actualNativeSolution .upper) (windowPoint n w) - windowProfileJet w)
        (windowProfileJet w - entranceSlope)
      rw [sub_add_sub_cancel] at hh
      have he := (hb n hn w hw).2.trans_le (min_le_left _ _)
      linarith [htrans w hw]
    · have he := (hb n hn entryCenter (mem_closedBall_self hr.le)).1
      rw [original_profile_center] at he
      exact he.le.trans (min_le_right _ _)
  let w : ℕ → ℂ := fun n => if hn : N ≤ n then Classical.choose (hroot n hn) else entryCenter
  have hw (n : ℕ) (hn : N ≤ n) :
      w n ∈ closedBall entryCenter r ∧
        actualNativeSolution .upper (windowPoint n (w n)) = -4 ∧
          ‖w n - entryCenter‖ ≤ (2 / ‖entranceSlope‖) *
            ‖actualNativeSolution .upper (windowPoint n entryCenter) + 4‖ := by
    dsimp only [w]
    rw [dite_eq_left hn]
    simpa only [sub_neg_eq_add] using Classical.choose_spec (hroot n hn)
  have hcenter : Tendsto (fun n => ‖actualNativeSolution .upper
      (windowPoint n entryCenter) + 4‖) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    obtain ⟨K, hK⟩ := hjet η hη
    filter_upwards [eventually_ge_atTop K] with n hn
    have hh := (hK n hn entryCenter (mem_closedBall_self hr.le)).1
    simpa only [original_profile_center, sub_neg_eq_add, dist_zero_right,
      Real.norm_eq_abs, abs_norm] using hh
  have hwlim : Tendsto w atTop (𝓝 entryCenter) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hh := hcenter.const_mul (2 / ‖entranceSlope‖)
    simp only [mul_zero] at hh
    apply squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg (w n - entryCenter))) _ hh
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hw n hn).2.2
  have herr : Tendsto (fun n => deriv (actualNativeSolution .upper) (windowPoint n (w n)) -
      windowProfileJet (w n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    obtain ⟨K, hK⟩ := hjet η hη
    filter_upwards [eventually_ge_atTop K, eventually_ge_atTop N] with n hn hnN
    simpa only [dist_zero_right] using (hK n hn (w n) (hw n hnN).1).2
  have hprofile := windowProfileJet_continuousAt_center.tendsto.comp hwlim
  rw [original_profile_center_jet] at hprofile
  have hderiv : Tendsto (fun n => deriv (actualNativeSolution .upper) (windowPoint n (w n)))
      atTop (𝓝 entranceSlope) := by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using herr.add hprofile
  refine ⟨w, N, ?_, ?_, hwlim, hderiv⟩
  · intro n hn
    dsimp only [w]
    rw [dite_eq_right (not_le.mpr hn)]
  · intro n hn
    exact ⟨actual_window_native_regular n (w n) (ha n hn (w n) (hw n hn).1), (hw n hn).2.1⟩

/-- Leading genuine h=-4 entrance points of the same actual upper germ,
with original integer indexing, ordinary jets and the actual polynomial energy. -/
theorem exists_actual_native_entrance_sequence :
    ∃ w x : ℕ → ℂ, ∃ N : ℕ,
      (∀ n : ℕ, x n = windowPoint n (w n)) ∧
      (∀ n : ℕ, n < N → w n = entryCenter) ∧
      (∀ n : ℕ, N ≤ n →
        AnalyticAt ℂ (actualNativeSolution .upper) (x n) ∧ actualNativeSolution .upper (x n) = -4) ∧
      Tendsto w atTop (𝓝 entryCenter) ∧
      Tendsto (fun n => deriv (actualNativeSolution .upper) (x n)) atTop (𝓝 entranceSlope) ∧
      Tendsto (fun n => ‖x n‖) atTop atTop ∧
      Tendsto (fun n => x n + ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * I +
        ((Real.log (2 * Real.pi * (n : ℝ)) / 2 : ℝ) : ℂ) - entryCenter) atTop (𝓝 0) ∧
      Tendsto (fun n => actualNativeEnergy .upper (x n)) atTop (𝓝 0) := by
  obtain ⟨w, N, hfallback, hroot, hwlim, hdlim⟩ := exists_actual_entrance_parameters
  let x : ℕ → ℂ := fun n => windowPoint n (w n)
  have him : Tendsto (fun n => (w n).im) atTop (𝓝 entryCenter.im) :=
    Complex.continuous_im.continuousAt.tendsto.comp hwlim
  have hxnorm : Tendsto (fun n => ‖x n‖) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro B
    filter_upwards [windowScale_tendsto.eventually_ge_atTop (B + entryCenter.im + 1),
      him.eventually_le_const (lt_add_one entryCenter.im)] with n hn hni
    have hxi : (x n).im = -windowScale n + (w n).im := by simp [x, windowPoint, windowScale]
    have hh := (neg_le_abs ((x n).im)).trans (Complex.abs_im_le_norm (x n))
    rw [hxi] at hh
    linarith
  have hxpos : Tendsto (fun n => x n + ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * I +
      ((Real.log (2 * Real.pi * (n : ℝ)) / 2 : ℝ) : ℂ) - entryCenter) atTop (𝓝 0) := by
    convert hwlim.sub_const entryCenter using 1
    · ext n
      unfold x windowPoint
      ring
    · simp
  have hhlim : Tendsto (fun n => actualNativeSolution .upper (x n)) atTop (𝓝 (-4)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hroot n hn).2.symm
  have he := ((hdlim.pow 2).sub (hhlim.pow 2)).sub ((hhlim.pow 3).div_const 3)
  have helim : Tendsto (fun n => actualNativeEnergy .upper (x n)) atTop (𝓝 0) := by
    have hzero : entranceSlope ^ 2 - (-4 : ℂ) ^ 2 - (-4 : ℂ) ^ 3 / 3 = 0 := by
      rw [entranceSlope_sq]
      norm_num
    simpa only [actualNativeEnergy, nativeEnergy, nativeEnergyPolynomial, hzero, x] using he
  exact ⟨w, x, N, (fun _ => rfl), hfallback, hroot, hwlim, hdlim, hxnorm, hxpos, helim⟩

end WP.Analysis.PainleveEntranceSequence
