import Papers.WP.Proof.Analysis.Painleve.CCH.ActualWindowEnergyInputs

/-! Genuine finite-horizontal energy transport, retaining the original
forcing and the curved gauge phase. -/
noncomputable section
namespace WP.Analysis.PainleveEntranceEnergy
open Set Filter Complex Metric MeasureTheory
open WP.External.PainleveAnalytic
open WP.Analysis.PainleveLogEntrance WP.Analysis.PainleveActualEntry
open WP.Analysis.PainleveBorel WP.Analysis.PainleveNativeActual
open WP.Analysis.PainleveSectorStable WP.Analysis.PainleveOrderedJumpActual
open WP.Analysis.PainleveNativeEnergy
open scoped Topology

lemma energy_transport_error_bound {x z v J : ℂ} {ρ L d : ℝ}
    (hρ : 16 ≤ ρ) (hL : 0 ≤ L) (hLd : L ≤ ρ / 2) (hd : 0 ≤ d)
    (hz : ρ / 2 ≤ ‖z‖) (hxz : ‖x - z‖ ≤ L)
    (hv : ‖v‖ ≤ 512) (hJ : ‖J‖ ≤ 128) (he : ‖v - J‖ ≤ d + 128 / ρ) :
    ‖2 * (x / z) * v ^ 2 - (784 / 625 : ℂ) * (x / z ^ 4) * v -
      2 * J ^ 2 * (1 + 1 / (2 * z))‖ ≤ 2000000 * (L / ρ + d + 1 / ρ) := by
  have hρp : 0 < ρ := by linarith
  have hzp : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp hzp.ne'
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have hratio : ‖x / z - 1‖ ≤ 2 * L / ρ := by
    rw [show x / z - 1 = (x - z) / z by field_simp, norm_div]
    calc
      _ ≤ L / (ρ / 2) := by gcongr
      _ = _ := by ring
  have hratio2 : ‖x / z‖ ≤ 2 := by
    have hh := norm_add_le (x / z - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at hh
    have hh2 : 2 * L / ρ ≤ 1 := by apply (div_le_one hρp).mpr; linarith
    linarith
  have hdiff : ‖v ^ 2 - J ^ 2‖ ≤ (d + 128 / ρ) * 640 := by
    rw [show v ^ 2 - J ^ 2 = (v - J) * (v + J) by ring, norm_mul]
    have hh : ‖v + J‖ ≤ 640 := (norm_add_le _ _).trans (by linarith)
    gcongr
  have hJterm : ‖J ^ 2 / z‖ ≤ 32768 / ρ := by
    rw [norm_div, norm_pow]
    calc
      _ ≤ 16384 / (ρ / 2) := by gcongr; nlinarith [norm_nonneg J]
      _ = _ := by ring
  have hforcing : ‖(784 / 625 : ℂ) * (x / z ^ 4) * v‖ ≤ 4096 / ρ := by
    have hz3 : ‖z‖ ≤ ‖z‖ ^ 3 := by nlinarith [sq_nonneg (‖z‖ - 1)]
    have hx4 : ‖x / z ^ 4‖ ≤ 4 / ρ := by
      rw [show x / z ^ 4 = (x / z) / z ^ 3 by field_simp, norm_div, norm_pow]
      calc
        _ ≤ 2 / ‖z‖ := by gcongr
        _ ≤ 2 / (ρ / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hz
        _ = _ := by ring
    have hcoef : ‖(784 / 625 : ℂ)‖ ≤ 2 := by norm_num [norm_div]
    rw [norm_mul, norm_mul]
    calc
      _ ≤ 2 * (4 / ρ) * 512 := by gcongr
      _ = _ := by ring
  have hdecomp : 2 * (x / z) * v ^ 2 - (784 / 625 : ℂ) * (x / z ^ 4) * v -
      2 * J ^ 2 * (1 + 1 / (2 * z)) =
        2 * (x / z - 1) * v ^ 2 + 2 * (v ^ 2 - J ^ 2) - J ^ 2 / z -
          (784 / 625 : ℂ) * (x / z ^ 4) * v := by field_simp; ring
  have hfirst : ‖2 * (x / z - 1) * v ^ 2‖ ≤ 1048576 * (L / ρ) := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
    calc
      _ ≤ 2 * (2 * L / ρ) * 512 ^ 2 := by gcongr
      _ = _ := by ring
  have hsecond : ‖2 * (v ^ 2 - J ^ 2)‖ ≤ 1280 * d + 163840 / ρ := by
    rw [norm_mul, Complex.norm_ofNat]
    calc
      _ ≤ 2 * ((d + 128 / ρ) * 640) := by gcongr
      _ = _ := by ring
  rw [hdecomp]
  calc
    _ ≤ ‖2 * (x / z - 1) * v ^ 2 + 2 * (v ^ 2 - J ^ 2) - J ^ 2 / z‖ +
        ‖(784 / 625 : ℂ) * (x / z ^ 4) * v‖ := norm_sub_le _ _
    _ ≤ ‖2 * (x / z - 1) * v ^ 2‖ + ‖2 * (v ^ 2 - J ^ 2)‖ + ‖J ^ 2 / z‖ +
        ‖(784 / 625 : ℂ) * (x / z ^ 4) * v‖ := by
      gcongr
      apply (norm_sub_le _ _).trans
      gcongr
      exact norm_add_le _ _
    _ ≤ 2000000 * (L / ρ + d + 1 / ρ) := by
      simp only [div_eq_mul_inv] at hfirst hsecond hJterm hforcing ⊢
      nlinarith [mul_nonneg hL (inv_nonneg.mpr hρp.le), inv_nonneg.mpr hρp.le]

def energyComparison (x z₀ : ℂ) (u : ℝ) : ℂ :=
  x * actualNativeEnergy .upper (z₀ - (u : ℂ)) -
    profileEnergyPrimitive (entrancePhase (z₀ - (u : ℂ)))

def energyComparisonSlope (x z₀ : ℂ) (u : ℝ) : ℂ :=
  2 * (x / (z₀ - (u : ℂ))) * deriv (actualNativeSolution .upper) (z₀ - (u : ℂ)) ^ 2 -
    (784 / 625 : ℂ) * (x / (z₀ - (u : ℂ)) ^ 4) *
      deriv (actualNativeSolution .upper) (z₀ - (u : ℂ)) -
    2 * profileVelocity (entrancePhase (z₀ - (u : ℂ))) ^ 2 *
      (1 + 1 / (2 * (z₀ - (u : ℂ))))

lemma energyComparison_hasDerivAt (x z₀ : ℂ) (u : ℝ)
    (hz : (z₀ - (u : ℂ)) / (PainleveNativeActual.action : ℂ) ∈ slitPlane)
    (hs : z₀ - (u : ℂ) ∈ slitPlane) (hq : entrancePhase (z₀ - (u : ℂ)) ≠ 12)
    (ha : AnalyticAt ℂ (actualNativeSolution .upper) (z₀ - (u : ℂ))) :
    HasDerivAt (energyComparison x z₀) (energyComparisonSlope x z₀ u) u := by
  have hp := (hasDerivAt_const (u : ℂ) z₀).sub (hasDerivAt_id (u : ℂ))
  have he₀ := (actualNativeEnergy_hasDerivAt .upper _ hz ha).comp (u : ℂ) hp
  have he := he₀.comp_ofReal.const_mul x
  have hd := he.sub (profileEnergyPrimitive_horizontal_chain z₀ u hs hq)
  convert hd using 1
  · rfl
  · unfold energyComparisonSlope nativeEnergyFlux
    ring

lemma energyComparisonSlope_continuousOn (x z₀ : ℂ) (L : ℝ)
    (hc : ∀ u ∈ Icc (0 : ℝ) L,
      (z₀ - (u : ℂ)) / (PainleveNativeActual.action : ℂ) ∈ slitPlane ∧
      z₀ - (u : ℂ) ∈ slitPlane ∧ entrancePhase (z₀ - (u : ℂ)) ≠ 12 ∧
      AnalyticAt ℂ (actualNativeSolution .upper) (z₀ - (u : ℂ))) :
    ContinuousOn (energyComparisonSlope x z₀) (Icc (0 : ℝ) L) := by
  intro u hu
  have hc₀ := hc u hu
  have hz0 := slitPlane_ne_zero hc₀.2.1
  have hp : ContinuousAt (fun t : ℝ => z₀ - (t : ℂ)) u := by fun_prop
  have hv : ContinuousAt (fun t : ℝ => deriv (actualNativeSolution .upper)
      (z₀ - (t : ℂ))) u := ContinuousAt.comp
        (f := fun t : ℝ => z₀ - (t : ℂ)) (g := deriv (actualNativeSolution .upper))
        hc₀.2.2.2.deriv.continuousAt hp
  have hq : ContinuousAt (fun t : ℝ => entrancePhase (z₀ - (t : ℂ))) u :=
    ContinuousAt.comp (f := fun t : ℝ => z₀ - (t : ℂ)) (g := entrancePhase)
      (entrancePhase_hasDerivAt hc₀.2.1).continuousAt hp
  have hJ₀ : ContinuousAt profileVelocity (entrancePhase (z₀ - (u : ℂ))) :=
    continuousAt_id.neg.mul (entranceProfileD1_hasDerivAt hc₀.2.2.1).continuousAt
  have hJ := ContinuousAt.comp (f := fun t : ℝ => entrancePhase (z₀ - (t : ℂ)))
    (g := profileVelocity) hJ₀ hq
  have hdiv := (continuousAt_const (y := x)).div hp hz0
  have hdiv4 := (continuousAt_const (y := x)).div (hp.pow 4) (pow_ne_zero 4 hz0)
  have hkin := (continuousAt_const (y := (1 : ℂ))).add
    ((continuousAt_const (y := (1 : ℂ))).div
      ((continuousAt_const (y := (2 : ℂ))).mul hp) (mul_ne_zero (by norm_num) hz0))
  have h1 := ((continuousAt_const (y := (2 : ℂ))).mul hdiv).mul (hv.pow 2)
  have h2 := ((continuousAt_const (y := (784 / 625 : ℂ))).mul hdiv4).mul hv
  have h3 := ((continuousAt_const (y := (2 : ℂ))).mul (hJ.pow 2)).mul hkin
  exact ((h1.sub h2).sub h3).continuousWithinAt

/-- Exact actual finite horizontal FTC, including the original forcing.
The phase contribution is evaluated on its real curved principal-gauge path. -/
theorem energyComparison_integral (x z₀ : ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hc : ∀ u ∈ Icc (0 : ℝ) L,
      (z₀ - (u : ℂ)) / (PainleveNativeActual.action : ℂ) ∈ slitPlane ∧
      z₀ - (u : ℂ) ∈ slitPlane ∧ entrancePhase (z₀ - (u : ℂ)) ≠ 12 ∧
      AnalyticAt ℂ (actualNativeSolution .upper) (z₀ - (u : ℂ))) :
    energyComparison x z₀ L - energyComparison x z₀ 0 =
      ∫ u : ℝ in (0 : ℝ)..L, energyComparisonSlope x z₀ u := by
  have hi : IntervalIntegrable (energyComparisonSlope x z₀) volume 0 L :=
    (energyComparisonSlope_continuousOn x z₀ L hc).intervalIntegrable_of_Icc hL
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
  intro u hu
  have hu' : u ∈ Icc (0 : ℝ) L := by simpa only [uIcc_of_le hL] using hu
  exact energyComparison_hasDerivAt x z₀ u (hc u hu').1 (hc u hu').2.1
    (hc u hu').2.2.1 (hc u hu').2.2.2

lemma energyComparison_integral_bound (x z₀ : ℂ) {L D : ℝ} (hL : 0 ≤ L)
    (hc : ∀ u ∈ Icc (0 : ℝ) L,
      (z₀ - (u : ℂ)) / (PainleveNativeActual.action : ℂ) ∈ slitPlane ∧
      z₀ - (u : ℂ) ∈ slitPlane ∧ entrancePhase (z₀ - (u : ℂ)) ≠ 12 ∧
      AnalyticAt ℂ (actualNativeSolution .upper) (z₀ - (u : ℂ)))
    (hb : ∀ u ∈ Icc (0 : ℝ) L, ‖energyComparisonSlope x z₀ u‖ ≤ D) :
    ‖energyComparison x z₀ L - energyComparison x z₀ 0‖ ≤ D * L := by
  rw [energyComparison_integral x z₀ hL hc]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu => by
    have hu' : u ∈ Icc (0 : ℝ) L := by
      rw [uIoc_of_le hL] at hu
      exact ⟨hu.1.le, hu.2⟩
    exact hb u hu')
  simpa only [sub_zero, abs_of_nonneg hL] using hh

lemma actual_velocity_profile_control {z : ℂ} {ρ d : ℝ} (hρ : 16 ≤ ρ)
    (hz : z ∈ slitPlane) (hn : ρ / 2 ≤ ‖z‖)
    (hq : (entrancePhase z).re ≤ 0) (hqn : ‖entrancePhase z‖ ≤ 32)
    (ha : AnalyticAt ℂ (actualNativeSolution .upper) z)
    (hd : d ≤ 1) (he : ‖deriv actualEntranceError z‖ ≤ d) :
    ‖profileVelocity (entrancePhase z)‖ ≤ 128 ∧
    ‖deriv (actualNativeSolution .upper) z‖ ≤ 512 ∧
    ‖deriv (actualNativeSolution .upper) z - profileVelocity (entrancePhase z)‖ ≤ d + 128 / ρ := by
  have hρp : 0 < ρ := by linarith
  have hJ : ‖profileVelocity (entrancePhase z)‖ ≤ 128 := by
    rw [profileVelocity, norm_mul, norm_neg]
    calc
      _ ≤ 32 * 4 := mul_le_mul hqn (entranceProfileD1_norm_le hq hqn)
        (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hm := entranceModel_analyticAt hz (phase_ne_twelve_of_re hq)
  have hmd : deriv entranceModel z =
      profileVelocity (entrancePhase z) * (1 + 1 / (2 * z)) := by
    rw [(entranceModel_hasDerivAt hz (phase_ne_twelve_of_re hq)).deriv]
    unfold profileVelocity nativeLogDerivative
    ring
  have hmodel : ‖deriv entranceModel z - profileVelocity (entrancePhase z)‖ ≤ 128 / ρ := by
    rw [hmd, show profileVelocity (entrancePhase z) * (1 + 1 / (2 * z)) -
      profileVelocity (entrancePhase z) = profileVelocity (entrancePhase z) / (2 * z) by ring,
      norm_div, norm_mul, Complex.norm_ofNat]
    calc
      _ ≤ 128 / (2 * (ρ / 2)) := by gcongr
      _ = _ := by ring
  have hae : deriv actualEntranceError z =
      deriv (actualNativeSolution .upper) z - deriv entranceModel z :=
    deriv_sub ha.differentiableAt hm.differentiableAt
  rw [hae] at he
  have hdiff : ‖deriv (actualNativeSolution .upper) z - profileVelocity (entrancePhase z)‖ ≤
      d + 128 / ρ := by
    have hh := norm_add_le (deriv (actualNativeSolution .upper) z - deriv entranceModel z)
      (deriv entranceModel z - profileVelocity (entrancePhase z))
    rw [sub_add_sub_cancel] at hh
    linarith
  refine ⟨hJ, ?_, hdiff⟩
  have hh := norm_add_le (deriv (actualNativeSolution .upper) z -
    profileVelocity (entrancePhase z)) (profileVelocity (entrancePhase z))
  rw [sub_add_cancel] at hh
  have hfrac : 128 / ρ ≤ 8 := (div_le_iff₀ hρp).mpr (by linarith)
  linarith

lemma window_endpoint_distance (n : ℕ) (w : ℂ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (windowLength n w)) :
    ‖windowPoint n w - (windowStart n w - (u : ℂ))‖ ≤ windowLength n w := by
  rw [← window_endpoint]
  have he : windowStart n w - (windowLength n w : ℂ) -
      (windowStart n w - (u : ℂ)) = ((u - windowLength n w : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hu.2])]
  linarith [hu.1]

/-- Actual transport error tends to zero along every convergent moving
window parameter. The full segment bounds, including regularity, are supplied. -/
theorem actual_window_energy_increment (w : ℕ → ℂ) (hw : Tendsto w atTop (𝓝 entryCenter)) :
    Tendsto (fun n =>
      energyComparison (windowPoint n (w n)) (windowStart n (w n)) (windowLength n (w n)) -
        energyComparison (windowPoint n (w n)) (windowStart n (w n)) 0) atTop (𝓝 0) := by
  obtain ⟨δ, B, hδ, hB, N, hdata⟩ := actual_window_energy_inputs
  let L := fun n => windowLength n (w n)
  let d := fun n => B * energyWindowRate n
  let e := fun n => 2000000 * (L n ^ 2 / windowScale n +
    B * (L n * energyWindowRate n) + L n / windowScale n)
  have hbud := moving_window_scalar_budgets w hw
  have he : Tendsto e atTop (𝓝 0) := by
    have hh := ((hbud.2.1.add (hbud.1.const_mul B)).add hbud.2.2).const_mul 2000000
    simpa only [add_zero, mul_zero, e, L] using hh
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
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hbound, he.eventually_lt_const hε] with n hn hεn
  simpa only [dist_zero_right] using hn.trans_lt hεn

lemma moving_window_start_geometry (w : ℕ → ℂ) (hw : Tendsto w atTop (𝓝 entryCenter)) :
    ∀ᶠ n : ℕ in atTop, ∃ t : ℝ, 0 < t ∧
      windowStart n (w n) = -(t : ℂ) * I ∧
      windowScale n / 2 ≤ t ∧ 0 ≤ windowLength n (w n) ∧
      windowLength n (w n) ≤ t ∧ ‖windowPoint n (w n)‖ ≤ 2 * t ∧
      Real.sqrt (windowScale n) / 2 ≤ Real.sqrt t := by
  let M := ‖entryCenter‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hclosed : ∀ᶠ n : ℕ in atTop, w n ∈ closedBall entryCenter 1 :=
    ((Metric.tendsto_nhds.mp hw) 1 (by norm_num)).mono
      (fun n hn => mem_closedBall.mpr hn.le)
  have hbud := (moving_window_scalar_budgets w hw).2.2
  have hlog := Real.tendsto_log_atTop.comp windowScale_tendsto
  filter_upwards [hclosed, windowScale_tendsto.eventually_ge_atTop (2 * (M + 1)),
    hlog.eventually_ge_atTop (2 * M),
    hbud.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hω hρ hln hfrac
  dsimp only [Function.comp_def] at hln
  have hρp : 0 < windowScale n := by linarith
  have hwr := (Complex.abs_re_le_norm (w n)).trans (window_closedBall_norm hω)
  have hwi := (Complex.abs_im_le_norm (w n)).trans (window_closedBall_norm hω)
  let t := windowScale n - (w n).im
  have htrho : windowScale n / 2 ≤ t := by
    dsimp [t]
    dsimp [M] at hρ
    linarith [le_abs_self (w n).im]
  have ht : 0 < t := by linarith
  have hstart : windowStart n (w n) = -(t : ℂ) * I := by
    unfold windowStart t
    push_cast
    ring
  have hL : 0 ≤ windowLength n (w n) := by
    unfold windowLength
    dsimp [M] at hln
    linarith [abs_le.mp hwr]
  have hLρ : windowLength n (w n) ≤ windowScale n / 2 := by
    have hh := (div_le_iff₀ hρp).mp hfrac
    linarith
  have hnorm : ‖windowStart n (w n)‖ = t := by rw [hstart]; simp [abs_of_pos ht]
  have hxn : ‖windowPoint n (w n)‖ ≤ 2 * t := by
    have hh := norm_sub_le (windowStart n (w n)) (windowLength n (w n) : ℂ)
    rw [window_endpoint, hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL] at hh
    linarith
  have hs : Real.sqrt (windowScale n) / 2 ≤ Real.sqrt t := by
    nlinarith [Real.sq_sqrt hρp.le, Real.sq_sqrt ht.le,
      Real.sqrt_nonneg (windowScale n), Real.sqrt_nonneg t]
  exact ⟨t, ht, hstart, htrho, hL, hLρ.trans htrho, hxn, hs⟩

/-- The moving starts remain on the actual negative imaginary line.
Their scaled actual energy and their exact gauge phase both tend to zero. -/
theorem actual_initial_energy_and_phase (w : ℕ → ℂ) (hw : Tendsto w atTop (𝓝 entryCenter)) :
    Tendsto (fun n => windowPoint n (w n) *
      actualNativeEnergy .upper (windowStart n (w n))) atTop (𝓝 0) ∧
    Tendsto (fun n => entrancePhase (windowStart n (w n))) atTop (𝓝 0) := by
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
  have hsmall (A : ℝ) : Tendsto (fun n => A / Real.sqrt (windowScale n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp windowScale_tendsto)
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hbound, (hsmall (4 * C)).eventually_lt_const hε] with n hn hεn
    simpa only [dist_zero_right] using hn.1.trans_lt hεn
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hbound, (hsmall (2 * ‖nativeStokesMultiplier‖)).eventually_lt_const hε]
      with n hn hεn
    simpa only [dist_zero_right] using hn.2.trans_lt hεn

lemma moving_window_endpoint_phase (w : ℕ → ℂ) (hw : Tendsto w atTop (𝓝 entryCenter)) :
    Tendsto (fun n => entrancePhase (windowPoint n (w n))) atTop (𝓝 entryTargetPhase) := by
  obtain ⟨δ, hδ, hphase⟩ := actual_center_profile_disk
  have hclosed : ∀ᶠ n : ℕ in atTop, w n ∈ closedBall entryCenter δ :=
    ((Metric.tendsto_nhds.mp hw) δ hδ).mono (fun n hn => mem_closedBall.mpr hn.le)
  have herr : Tendsto (fun n => entrancePhase (windowPoint n (w n)) - windowPhase (w n))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := window_endpoint_phase_matching δ ε hδ hε (fun z hz => (hphase z hz).2)
    filter_upwards [hclosed, eventually_ge_atTop N] with n hn hnN
    simpa only [dist_zero_right] using (hN n hnN (w n) hn).2.2.2.2
  have hc : Continuous windowPhase := by unfold windowPhase; fun_prop
  have hh := hc.continuousAt.tendsto.comp hw
  rw [windowPhase_at_center] at hh
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using herr.add hh

/-- Scaled-energy entrance coefficient for the same actual solution.
The normal moving-coordinate convergence is the only input, and is supplied
by the existing actual entrance construction in the final application. -/
theorem actual_window_scaled_energy (w : ℕ → ℂ) (hw : Tendsto w atTop (𝓝 entryCenter)) :
    Tendsto (fun n => windowPoint n (w n) * actualNativeEnergy .upper (windowPoint n (w n)))
      atTop (𝓝 entranceEnergyCoefficient) := by
  have hinit := actual_initial_energy_and_phase w hw
  have hE0der := profileEnergyPrimitive_hasDerivAt (by norm_num : (0 : ℂ) ≠ 12)
  have hE0 := hE0der.continuousAt.tendsto.comp hinit.2
  rw [profileEnergyPrimitive_zero] at hE0
  have hstart : Tendsto (fun n => energyComparison (windowPoint n (w n))
      (windowStart n (w n)) 0) atTop (𝓝 0) := by
    simpa only [energyComparison, Complex.ofReal_zero, sub_zero, Function.comp_def] using
      hinit.1.sub hE0
  have hend := (actual_window_energy_increment w hw).add hstart
  simp only [sub_add_cancel, zero_add] at hend
  have hend' : Tendsto (fun n => windowPoint n (w n) *
      actualNativeEnergy .upper (windowPoint n (w n)) -
        profileEnergyPrimitive (entrancePhase (windowPoint n (w n)))) atTop (𝓝 0) := by
    simpa only [energyComparison, window_endpoint] using hend
  have hq12 : entryTargetPhase ≠ 12 :=
    phase_ne_twelve_of_re (by rw [entryTargetPhase_re]; norm_num)
  have hE := (profileEnergyPrimitive_hasDerivAt hq12).continuousAt.tendsto.comp
    (moving_window_endpoint_phase w hw)
  rw [profileEnergyPrimitive_at_entry] at hE
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using hend'.add hE

end WP.Analysis.PainleveEntranceEnergy
