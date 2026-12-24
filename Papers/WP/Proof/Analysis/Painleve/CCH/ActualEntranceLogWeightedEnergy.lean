import Papers.WP.Proof.Analysis.Painleve.CCH.ActualEntranceAssumption24
import Mathlib.Analysis.Asymptotics.Lemmas

noncomputable section
namespace WP.Analysis.PainleveInitialMatching
open Set Filter Complex Metric
open WP.Analysis.PainleveEntranceEnergy WP.Analysis.PainleveLogEntrance
open WP.Analysis.PainleveActualEntry WP.Analysis.PainleveEntranceSequence
open WP.Analysis.PainleveBorel WP.Analysis.PainleveNativeActual
open WP.Analysis.PainleveSectorStable WP.Analysis.PainleveOrderedJumpActual
open WP.Analysis.PainleveNativeEnergy
open scoped Topology

/-- Expose the genuine quantitative bound inside the accepted energy FTC proof. -/
theorem actual_window_increment_bound (w : ℕ → ℂ) (hw : Tendsto w atTop (𝓝 entryCenter)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      ‖energyComparison (windowPoint n (w n)) (windowStart n (w n)) (windowLength n (w n)) -
        energyComparison (windowPoint n (w n)) (windowStart n (w n)) 0‖ ≤
      2000000 * (windowLength n (w n) ^ 2 / windowScale n +
        B * (windowLength n (w n) * energyWindowRate n) +
        windowLength n (w n) / windowScale n) := by
  obtain ⟨δ, B, hδ, hB, N, hdata⟩ := actual_window_energy_inputs
  let L := fun n => windowLength n (w n)
  let d := fun n => B * energyWindowRate n
  let e := fun n => 2000000 * (L n ^ 2 / windowScale n +
    B * (L n * energyWindowRate n) + L n / windowScale n)
  have hbud := moving_window_scalar_budgets w hw
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [mul_zero, d] using energyWindowRate_tendsto.const_mul B
  have hclosed : ∀ᶠ n : ℕ in atTop, w n ∈ closedBall entryCenter δ :=
    ((Metric.tendsto_nhds.mp hw) δ hδ).mono (fun n hn => mem_closedBall.mpr hn.le)
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖energyComparison (windowPoint n (w n)) (windowStart n (w n)) (L n) -
        energyComparison (windowPoint n (w n)) (windowStart n (w n)) 0‖ ≤ e n := by
    filter_upwards [eventually_ge_atTop N, hclosed,
      hd.eventually_le_const (by norm_num : (0 : ℝ) < 1),
      hbud.2.2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn hω hsmall hfrac
    obtain ⟨hL, _, hρ, hp⟩ := hdata n hn (w n) hω
    have hρp : 0 < windowScale n := by linarith
    have hLd : L n ≤ windowScale n / 2 := by
      have hh := (div_le_iff₀ hρp).mp hfrac
      dsimp [L]
      linarith
    have hdp : 0 ≤ d n := mul_nonneg hB.le (Real.rpow_nonneg (by
      unfold windowScale
      positivity) _)
    have hc (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (L n)) :
        (windowStart n (w n) - (u : ℂ)) / (PainleveNativeActual.action : ℂ) ∈ slitPlane ∧
        windowStart n (w n) - (u : ℂ) ∈ slitPlane ∧
        entrancePhase (windowStart n (w n) - (u : ℂ)) ≠ 12 ∧
        AnalyticAt ℂ (actualNativeSolution .upper) (windowStart n (w n) - (u : ℂ)) := by
      obtain ⟨ha, _, _, hchart, hslit, hre, _⟩ := hp u hu
      exact ⟨hchart, hslit, phase_ne_twelve_of_re hre, ha⟩
    have hD (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (L n)) :
        ‖energyComparisonSlope (windowPoint n (w n)) (windowStart n (w n)) u‖ ≤
          2000000 * (L n / windowScale n + d n + 1 / windowScale n) := by
      obtain ⟨ha, hjet, hzn, _, hslit, hre, hqn⟩ := hp u hu
      have hj := (norm_le_pi_norm (actualReverseErrorJet (windowStart n (w n)) u) 1).trans hjet
      change ‖deriv actualEntranceError (windowStart n (w n) - (u : ℂ))‖ ≤ d n at hj
      have hv := actual_velocity_profile_control hρ hslit hzn hre hqn ha hsmall hj
      exact energy_transport_error_bound hρ hL hLd hdp hzn
        (window_endpoint_distance n (w n) hu) hv.2.1 hv.1 hv.2.2
    have hh := energyComparison_integral_bound (windowPoint n (w n)) (windowStart n (w n))
      hL hc hD
    apply hh.trans_eq
    dsimp only [e, d]
    ring
  exact ⟨B, hB, hbound⟩

lemma log_power_rpow_decay (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => Real.log (windowScale n) ^ k * (windowScale n) ^ (-a))
      atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) ha).tendsto_div_nhds_zero.comp
    windowScale_tendsto
  apply h.congr'
  filter_upwards [windowScale_tendsto.eventually_ge_atTop 0] with n hn
  dsimp only [Function.comp_def]
  rw [Real.rpow_natCast, Real.rpow_neg hn, div_eq_mul_inv]

lemma weighted_of_bound {f : ℕ → ℂ} {b : ℕ → ℝ}
    (hb : Tendsto (fun n => Real.log (windowScale n) * b n) atTop (𝓝 0))
    (hf : ∀ᶠ n : ℕ in atTop, ‖f n‖ ≤ b n) :
    Tendsto (fun n => (Real.log (windowScale n) : ℂ) * f n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hf, windowScale_tendsto.eventually_ge_atTop 1,
    hb.eventually_lt_const hε] with n hn hρ he
  rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg hρ)]
  exact (mul_le_mul_of_nonneg_left hn (Real.log_nonneg hρ)).trans_lt he

lemma weighted_scalar_budgets (w : ℕ → ℂ) (hw : Tendsto w atTop (𝓝 entryCenter)) :
    Tendsto (fun n => Real.log (windowScale n) *
      (windowLength n (w n) * energyWindowRate n)) atTop (𝓝 0) ∧
    Tendsto (fun n => Real.log (windowScale n) *
      (windowLength n (w n) ^ 2 / windowScale n)) atTop (𝓝 0) ∧
    Tendsto (fun n => Real.log (windowScale n) *
      (windowLength n (w n) / windowScale n)) atTop (𝓝 0) := by
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hw
  have h2 := log_power_rpow_decay 2 (by norm_num : (0 : ℝ) < 1 / 8)
  have h1 := log_power_rpow_decay 1 (by norm_num : (0 : ℝ) < 1 / 8)
  have hd (k : ℕ) : Tendsto (fun n => Real.log (windowScale n) ^ k / windowScale n)
      atTop (𝓝 0) := by
    simpa only [Real.rpow_neg_one, div_eq_mul_inv] using
      log_power_rpow_decay k (by norm_num : (0 : ℝ) < 1)
  constructor
  · convert (h2.div_const 2).sub (hre.mul h1) using 1
    · ext n
      unfold windowLength energyWindowRate
      simp only [Function.comp_apply]
      ring
    · simp
  constructor
  · convert ((hd 3 |>.div_const 4).sub (hre.mul (hd 2))).add
      ((hre.pow 2).mul (hd 1)) using 1
    · ext n
      unfold windowLength
      simp only [Function.comp_apply]
      ring
    · simp
  · convert (hd 2 |>.div_const 2).sub (hre.mul (hd 1)) using 1
    · ext n
      unfold windowLength
      simp only [Function.comp_apply]
      ring
    · simp

lemma weighted_window_increment (w : ℕ → ℂ) (hw : Tendsto w atTop (𝓝 entryCenter)) :
    Tendsto (fun n => (Real.log (windowScale n) : ℂ) *
      (energyComparison (windowPoint n (w n)) (windowStart n (w n)) (windowLength n (w n)) -
        energyComparison (windowPoint n (w n)) (windowStart n (w n)) 0)) atTop (𝓝 0) := by
  obtain ⟨B, _, hb⟩ := actual_window_increment_bound w hw
  apply weighted_of_bound _ hb
  have h := weighted_scalar_budgets w hw
  convert ((h.2.1.add (h.1.const_mul B)).add h.2.2).const_mul 2000000 using 1
  · ext n
    ring
  · simp

/-- True inverse-square-root bounds at the same moving initial points. -/
lemma actual_start_bounds (w : ℕ → ℂ) (hw : Tendsto w atTop (𝓝 entryCenter)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ‖windowPoint n (w n) * actualNativeEnergy .upper (windowStart n (w n))‖ ≤
        4 * C / Real.sqrt (windowScale n) ∧
      ‖entrancePhase (windowStart n (w n))‖ ≤
        2 * ‖nativeStokesMultiplier‖ / Real.sqrt (windowScale n) := by
  obtain ⟨C, T, hC, hT, hb⟩ := actual_negative_initial_energy
  have hgeom := moving_window_start_geometry w hw
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖windowPoint n (w n) * actualNativeEnergy .upper (windowStart n (w n))‖ ≤
        4 * C / Real.sqrt (windowScale n) ∧
      ‖entrancePhase (windowStart n (w n))‖ ≤
        2 * ‖nativeStokesMultiplier‖ / Real.sqrt (windowScale n) := by
    filter_upwards [hgeom, windowScale_tendsto.eventually_ge_atTop (2 * T)] with n hg hρ
    obtain ⟨t, ht, hstart, htrho, _, _, hxn, hs⟩ := hg
    have htT : T ≤ t := by linarith
    have hρp : 0 < windowScale n := by linarith
    have hsρ : 0 < Real.sqrt (windowScale n) := Real.sqrt_pos.mpr hρp
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    constructor
    · rw [norm_mul]
      calc
        _ ≤ (2 * t) * (C / (t * Real.sqrt t)) := by rw [hstart]; gcongr; exact hb t htT
        _ = 2 * C / Real.sqrt t := by field_simp
        _ ≤ 2 * C / (Real.sqrt (windowScale n) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hs
        _ = _ := by ring
    · rw [entrancePhase, norm_mul, hstart, entryGauge_negative_norm ht]
      calc
        _ = ‖nativeStokesMultiplier‖ / Real.sqrt t := by ring
        _ ≤ ‖nativeStokesMultiplier‖ / (Real.sqrt (windowScale n) / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hs
        _ = _ := by ring
  exact ⟨C, hC, hbound⟩

lemma weighted_sqrt_decay (A : ℝ) :
    Tendsto (fun n => Real.log (windowScale n) * (A / Real.sqrt (windowScale n)))
      atTop (𝓝 0) := by
  have h := log_power_rpow_decay 1 (by norm_num : (0 : ℝ) < 1 / 2)
  have h' : Tendsto (fun n => Real.log (windowScale n) / Real.sqrt (windowScale n))
      atTop (𝓝 0) := by
    apply h.congr'
    filter_upwards [windowScale_tendsto.eventually_ge_atTop 0] with n hn
    simp only [pow_one, Real.sqrt_eq_rpow, Real.rpow_neg hn, div_eq_mul_inv]
  convert h'.const_mul A using 1
  · ext n; ring
  · simp

lemma weighted_differentiable_sub {f : ℂ → ℂ} {q : ℕ → ℂ} {a : ℂ}
    (hf : DifferentiableAt ℂ f a) (hq : Tendsto q atTop (𝓝 a))
    (he : Tendsto (fun n => (Real.log (windowScale n) : ℂ) * (q n - a))
      atTop (𝓝 0)) :
    Tendsto (fun n => (Real.log (windowScale n) : ℂ) * (f (q n) - f a))
      atTop (𝓝 0) :=
  ((Asymptotics.isBigO_refl (fun n => (Real.log (windowScale n) : ℂ)) atTop).mul
    (hf.isBigO_sub.comp_tendsto hq)).trans_tendsto he

lemma weighted_start_comparison (w : ℕ → ℂ) (hw : Tendsto w atTop (𝓝 entryCenter)) :
    Tendsto (fun n => (Real.log (windowScale n) : ℂ) *
      energyComparison (windowPoint n (w n)) (windowStart n (w n)) 0) atTop (𝓝 0) := by
  obtain ⟨C, _, hb⟩ := actual_start_bounds w hw
  have henergy := weighted_of_bound (weighted_sqrt_decay (4 * C))
    (hb.mono fun _ hn => hn.1)
  have hphase := weighted_of_bound (weighted_sqrt_decay (2 * ‖nativeStokesMultiplier‖))
    (hb.mono fun _ hn => hn.2)
  have hp : Tendsto (fun n => (Real.log (windowScale n) : ℂ) *
      (entrancePhase (windowStart n (w n)) - 0)) atTop (𝓝 0) := by simpa using hphase
  have hE := weighted_differentiable_sub
    (profileEnergyPrimitive_hasDerivAt (by norm_num : (0 : ℂ) ≠ 12)).differentiableAt
    (actual_initial_energy_and_phase w hw).2 hp
  simpa only [energyComparison, Complex.ofReal_zero, sub_zero, profileEnergyPrimitive_zero,
    mul_sub, sub_zero] using henergy.sub hE

/-- The actual profile equation factors at its two genuine distinct entrance roots. -/
lemma entrance_profile_factor {q : ℂ} (hq : q ≠ 12) :
    entranceProfile q + 4 =
      4 * (q - entryTargetPhase) * (q - star entryTargetPhase) / (q - 12) ^ 2 := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  unfold entranceProfile entryTargetPhase
  simp only [star_mul, star_add, star_neg, star_one, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  field_simp [sub_ne_zero.mpr hq]
  have hi : ((Real.sqrt 3 : ℂ) * I) ^ 2 = -3 := by
    rw [mul_pow, hs, I_sq]
    norm_num
  linear_combination 144 * hi


lemma entryTargetPhase_ne_conj : entryTargetPhase ≠ star entryTargetPhase := by
  intro h
  have hi := congrArg Complex.im h
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  simp [entryTargetPhase] at hi
  linarith

lemma weighted_endpoint_profile (w : ℕ → ℂ) (hw : Tendsto w atTop (𝓝 entryCenter))
    (hroot : ∀ᶠ n : ℕ in atTop, actualNativeSolution .upper (windowPoint n (w n)) = -4) :
    Tendsto (fun n => (Real.log (windowScale n) : ℂ) *
      (entranceProfile (entrancePhase (windowPoint n (w n))) + 4)) atTop (𝓝 0) := by
  obtain ⟨δ, B, hδ, _, N, hb⟩ := actual_window_energy_inputs
  apply weighted_of_bound (b := fun n => B * energyWindowRate n) (by
    simpa only [mul_assoc, mul_left_comm, mul_zero] using
      log_mul_energyWindowRate_tendsto.const_mul B)
  have hclosed : ∀ᶠ n : ℕ in atTop, w n ∈ closedBall entryCenter δ :=
    ((Metric.tendsto_nhds.mp hw) δ hδ).mono (fun _ hn => mem_closedBall.mpr hn.le)
  filter_upwards [hroot, hclosed, eventually_ge_atTop N] with n hr hc hn
  obtain ⟨hL, _, _, hp⟩ := hb n hn (w n) hc
  have hj := (norm_le_pi_norm (actualReverseErrorJet (windowStart n (w n))
    (windowLength n (w n))) 0).trans (hp _ ⟨hL, le_rfl⟩).2.1
  change ‖actualEntranceError (windowStart n (w n) - (windowLength n (w n) : ℂ))‖ ≤ _ at hj
  rw [window_endpoint, actualEntranceError, entranceModel, hr] at hj
  convert hj using 1
  rw [show (-4 : ℂ) - entranceProfile (entrancePhase (windowPoint n (w n))) =
    -(entranceProfile (entrancePhase (windowPoint n (w n))) + 4) by ring, norm_neg]

lemma weighted_endpoint_phase (w : ℕ → ℂ) (hw : Tendsto w atTop (𝓝 entryCenter))
    (hroot : ∀ᶠ n : ℕ in atTop, actualNativeSolution .upper (windowPoint n (w n)) = -4) :
    Tendsto (fun n => (Real.log (windowScale n) : ℂ) *
      (entrancePhase (windowPoint n (w n)) - entryTargetPhase)) atTop (𝓝 0) := by
  have hq := moving_window_endpoint_phase w hw
  have hq12 : entryTargetPhase ≠ 12 :=
    phase_ne_twelve_of_re (by rw [entryTargetPhase_re]; norm_num)
  have hd : entryTargetPhase - star entryTargetPhase ≠ 0 :=
    sub_ne_zero.mpr entryTargetPhase_ne_conj
  have hratio := ((hq.sub_const 12).pow 2).div
    ((hq.sub_const (star entryTargetPhase)).const_mul 4)
    (mul_ne_zero (by norm_num) hd)
  have hh := (weighted_endpoint_profile w hw hroot).mul hratio
  simp only [zero_mul] at hh
  apply hh.congr'
  filter_upwards [hq.eventually_ne hq12,
    hq.eventually_ne entryTargetPhase_ne_conj] with n hn hn'
  have he := entrance_profile_factor hn
  simp only [Pi.div_apply]
  rw [he]
  field_simp [sub_ne_zero.mpr hn, sub_ne_zero.mpr hn']
 
/-- A log-weighted error for the SAME actual entrance root sequence. -/
theorem actual_root_log_weighted_scaled_energy (w : ℕ → ℂ)
    (hw : Tendsto w atTop (𝓝 entryCenter))
    (hroot : ∀ᶠ n : ℕ in atTop, actualNativeSolution .upper (windowPoint n (w n)) = -4) :
    Tendsto (fun n => (Real.log (windowScale n) : ℂ) *
      (windowPoint n (w n) * actualNativeEnergy .upper (windowPoint n (w n)) -
        entranceEnergyCoefficient)) atTop (𝓝 0) := by
  have he := (weighted_window_increment w hw).add (weighted_start_comparison w hw)
  simp only [mul_sub, sub_add_cancel, zero_add] at he
  have he' : Tendsto (fun n => (Real.log (windowScale n) : ℂ) *
      (windowPoint n (w n) * actualNativeEnergy .upper (windowPoint n (w n)) -
        profileEnergyPrimitive (entrancePhase (windowPoint n (w n))))) atTop (𝓝 0) := by
    simpa only [energyComparison, window_endpoint] using he
  have hq12 : entryTargetPhase ≠ 12 :=
    phase_ne_twelve_of_re (by rw [entryTargetPhase_re]; norm_num)
  have hE := weighted_differentiable_sub (profileEnergyPrimitive_hasDerivAt hq12).differentiableAt
    (moving_window_endpoint_phase w hw) (weighted_endpoint_phase w hw hroot)
  rw [profileEnergyPrimitive_at_entry] at hE
  convert he'.add hE using 1
  · ext n
    ring
  · simp

end WP.Analysis.PainleveInitialMatching
