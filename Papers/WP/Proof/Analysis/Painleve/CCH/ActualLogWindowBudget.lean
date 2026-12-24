import Papers.WP.Proof.Analysis.Painleve.CCH.LogEntranceMeromorphicBootstrap
import Mathlib.Analysis.Complex.Convex

/-! Exact original logarithmic-window coordinates, uniform actual initial
data and phase/residual estimates, genuine same-PI no-pole continuation,
and uniform ordinary zero/first jets at the true window endpoints. -/
noncomputable section
namespace WP.Analysis.PainleveLogEntrance
open Set Filter Complex Metric
open WP.External.PainleveAnalytic
open PainleveActualEntry PainleveBorel PainleveSectorStable PainleveOrderedJumpActual
open PainleveNativeActual
open scoped Topology

def windowScale (n : ℕ) : ℝ := 2 * Real.pi * (n : ℝ)
def windowLength (n : ℕ) (w : ℂ) : ℝ := Real.log (windowScale n) / 2 - w.re
def windowStart (n : ℕ) (w : ℂ) : ℂ := ((-windowScale n + w.im : ℝ) : ℂ) * I

lemma windowScale_tendsto : Tendsto windowScale atTop atTop :=
  (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).const_mul_atTop
    (by positivity : 0 < 2 * Real.pi)

lemma window_endpoint (n : ℕ) (w : ℂ) :
    windowStart n w - (windowLength n w : ℂ) = windowPoint n w := by
  apply Complex.ext <;> simp [windowStart, windowLength, windowPoint, windowScale]
  all_goals ring

lemma window_closedBall_norm {δ : ℝ} {w : ℂ} (hw : w ∈ closedBall entryCenter δ) :
    ‖w‖ ≤ ‖entryCenter‖ + δ := by
  have hh := norm_add_le (w - entryCenter) entryCenter
  rw [sub_add_cancel] at hh
  have hd := mem_closedBall.mp hw
  rw [dist_eq_norm] at hd
  linarith

/-- All starts are actual negative-imaginary regular points of the same
upper solution. The only consumed asymptotic input is the proved absolute
C/t initial jet, and the uniform result retains that strength. -/
theorem actual_window_starts_initial_jet (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ w ∈ closedBall entryCenter δ,
        AnalyticAt ℂ (actualNativeSolution .upper) (windowStart n w) ∧
        ‖actualNativeSolution .upper (windowStart n w) -
          nativeStokesMultiplier * nativeGauge (windowStart n w)‖ ≤ C / windowScale n ∧
        ‖deriv (actualNativeSolution .upper) (windowStart n w) +
          nativeStokesMultiplier * nativeGauge (windowStart n w)‖ ≤ C / windowScale n := by
  obtain ⟨C, T, hC, hT, hb⟩ := actual_negative_initial_linear_jet
  let M := ‖entryCenter‖ + δ + 1
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (windowScale_tendsto.eventually_ge_atTop (2 * (T + M)))
  refine ⟨2 * C, by positivity, N, ?_⟩
  intro n hn w hw
  have hwM : ‖w‖ ≤ M := by dsimp [M]; linarith [window_closedBall_norm hw]
  have hMi : w.im ≤ M := (Complex.im_le_norm w).trans hwM
  have hMp : 0 < M := by dsimp [M]; positivity
  have hlarge := hN n hn
  let t := windowScale n - w.im
  have ht : T ≤ t := by dsimp [t]; linarith
  have hts : windowScale n / 2 ≤ t := by dsimp [t]; linarith
  have ht0 : 0 < t := (lt_trans (by norm_num : (0 : ℝ) < 1) hT).trans_le ht
  have hρ : 0 < windowScale n := by linarith
  have hstart : -(t : ℂ) * I = windowStart n w := by
    unfold windowStart t
    push_cast
    ring
  have hh := hb t ht
  rw [hstart] at hh
  have hbound : C / t ≤ (2 * C) / windowScale n := by
    apply (div_le_div_iff₀ ht0 hρ).mpr
    nlinarith
  exact ⟨hh.1, hh.2.1.trans hbound, hh.2.2.trans hbound⟩

lemma logarithmic_budget_identity {C ρ K M : ℝ} (hρ : 0 < ρ) :
    (C / ρ) * Real.exp ((7 / 4 : ℝ) * (Real.log ρ / 2 + M) + K) =
      C * Real.exp ((7 / 4 : ℝ) * M + K) * ρ ^ (-1 / 8 : ℝ) := by
  rw [Real.rpow_def_of_pos hρ]
  have he : (7 / 4 : ℝ) * (Real.log ρ / 2 + M) + K =
      ((7 / 4 : ℝ) * M + K) + (-1 / 8 : ℝ) * Real.log ρ + Real.log ρ := by ring
  rw [he, Real.exp_add, Real.exp_add, Real.exp_log hρ]
  field_simp

theorem window_scalar_budget (C K δ : ℝ) (hC : 0 ≤ C) (_hδ : 0 < δ) :
    ∃ b : ℕ → ℝ,
      Tendsto b atTop (𝓝 0) ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ w ∈ closedBall entryCenter δ,
        0 ≤ windowLength n w ∧
        (C / windowScale n) *
          Real.exp ((7 / 4 : ℝ) * windowLength n w + K) ≤ b n := by
  let M := ‖entryCenter‖ + δ
  let b : ℕ → ℝ := fun n => C * Real.exp ((7 / 4 : ℝ) * M + K) *
    (windowScale n) ^ (-1 / 8 : ℝ)
  have hb : Tendsto b atTop (𝓝 0) := by
    have hp := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp windowScale_tendsto
    simpa only [b, neg_div, mul_zero, Function.comp_def] using
      hp.const_mul (C * Real.exp ((7 / 4 : ℝ) * M + K))
  have hlog := Real.tendsto_log_atTop.comp windowScale_tendsto
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((windowScale_tendsto.eventually_ge_atTop 1).and (hlog.eventually_ge_atTop (2 * M)))
  refine ⟨b, hb, N, ?_⟩
  intro n hn w hw
  obtain ⟨hρ1, hlogρ⟩ := hN n hn
  dsimp only [Function.comp_def] at hlogρ
  have hρ : 0 < windowScale n := zero_lt_one.trans_le hρ1
  have hwr : |w.re| ≤ M := (Complex.abs_re_le_norm w).trans (window_closedBall_norm hw)
  have hLo : 0 ≤ windowLength n w := by unfold windowLength; linarith [abs_le.mp hwr]
  have hLi : windowLength n w ≤ Real.log (windowScale n) / 2 + M := by
    unfold windowLength
    linarith [abs_le.mp hwr]
  refine ⟨hLo, ?_⟩
  calc
    _ ≤ (C / windowScale n) *
        Real.exp ((7 / 4 : ℝ) * (Real.log (windowScale n) / 2 + M) + K) := by
      gcongr
    _ = b n := logarithmic_budget_identity hρ

def windowNormalizer (u : ℂ) : ℂ :=
  exp (-(log u + (Real.pi : ℂ) * I / 2) / 2)

lemma windowNormalizer_at_base : windowNormalizer (-I) = 1 := by
  rw [windowNormalizer, Complex.log_neg_I]
  convert Complex.exp_zero using 1
  congr 1
  ring

lemma windowNormalizer_continuousAt :
    ContinuousAt windowNormalizer (-I) := by
  have hs : (-I : ℂ) ∈ slitPlane := by right; simp
  have ha : AnalyticAt ℂ windowNormalizer (-I) :=
    ((((analyticAt_id.clog hs).add analyticAt_const).neg.div_const (c := (2 : ℂ))).cexp)
  exact ha.continuousAt

lemma nativeGauge_exp_log {z : ℂ} (hz : z ≠ 0) :
    nativeGauge z = exp (-z - log z / 2) := by
  unfold nativeGauge Complex.sqrt
  rw [Complex.cpow_def_of_ne_zero hz, ← Complex.exp_sub]
  congr 1

lemma complex_log_scale {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hz : z ≠ 0) :
    log z = (Real.log ρ : ℂ) + log (z / (ρ : ℂ)) := by
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have he : (ρ : ℂ) * (z / (ρ : ℂ)) = z := by field_simp
  calc
    _ = log ((ρ : ℂ) * (z / (ρ : ℂ))) := by rw [he]
    _ = _ := Complex.log_ofReal_mul hρ (div_ne_zero hz hρ0)

/-- Exact principal-log normalization on the actual horizontal path. The
integer exponential is evaluated, not introduced as a winding premise. -/
lemma actual_horizontal_phase_factor (n : ℕ) (w : ℂ) (s : ℝ)
    (hρ : 0 < windowScale n) (hz : windowStart n w - (s : ℂ) ≠ 0) :
    entrancePhase (windowStart n w - (s : ℂ)) =
      (Real.exp (s - windowLength n w) : ℂ) * windowPhase w *
        windowNormalizer ((windowStart n w - (s : ℂ)) / (windowScale n : ℂ)) := by
  let z := windowStart n w - (s : ℂ)
  let E : ℂ := ((s - windowLength n w : ℝ) : ℂ) +
    (Real.pi : ℂ) * I / 4 - w -
      (log (z / (windowScale n : ℂ)) + (Real.pi : ℂ) * I / 2) / 2
  have hper : exp ((windowScale n : ℂ) * I) = 1 := by
    convert Complex.exp_nat_mul_two_pi_mul_I n using 1
    congr 1
    unfold windowScale
    push_cast
    ring
  have he : -z - log z / 2 = E + (windowScale n : ℂ) * I := by
    rw [complex_log_scale hρ hz]
    apply Complex.ext <;> simp [E, z, windowStart, windowLength]
    all_goals ring
  have hright :
      (Real.exp (s - windowLength n w) : ℂ) * windowPhase w *
          windowNormalizer (z / (windowScale n : ℂ)) =
        nativeStokesMultiplier * exp E := by
    rw [windowPhase_original, windowNormalizer, Complex.ofReal_exp]
    calc
      _ = nativeStokesMultiplier *
          (exp ((s - windowLength n w : ℝ) : ℂ) *
            exp ((Real.pi : ℂ) * I / 4) * exp (-w) *
              exp (-(log (z / (windowScale n : ℂ)) + (Real.pi : ℂ) * I / 2) / 2)) := by ring
      _ = _ := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 2
        dsimp [E]
        ring
  change entrancePhase z = _
  rw [hright]
  unfold entrancePhase
  rw [nativeGauge_exp_log hz, he, Complex.exp_add, hper, mul_one]

/-- Every point of the logarithmic horizontal windows has the same
principal-log normalized direction, uniformly in the fixed complex disk. -/
theorem window_normalized_direction (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ w ∈ closedBall entryCenter δ,
      ∀ s ∈ Icc (0 : ℝ) (windowLength n w),
        0 < windowScale n ∧
        ‖(windowStart n w - (s : ℂ)) / (windowScale n : ℂ) + I‖ < ε ∧
        windowScale n / 2 ≤ ‖windowStart n w - (s : ℂ)‖ ∧
        (windowStart n w - (s : ℂ)).im < 0 := by
  let M := ‖entryCenter‖ + δ
  have hMp : 0 < M := by dsimp [M]; positivity
  have hl : Tendsto (fun n => Real.log (windowScale n) / windowScale n)
      atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero, Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp windowScale_tendsto
  have hi : Tendsto (fun n => (windowScale n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp windowScale_tendsto
  have hd : Tendsto (fun n => (Real.log (windowScale n) / 2 + 2 * M) /
      windowScale n) atTop (𝓝 0) := by
    have hh := (hl.div_const 2).add (hi.const_mul (2 * M))
    convert hh using 1
    · ext n
      ring
    · simp
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((windowScale_tendsto.eventually_ge_atTop (2 * M + 1)).and
      (hd.eventually_lt_const hε))
  refine ⟨N, ?_⟩
  intro n hn w hw s hs
  obtain ⟨hbig, hsmall⟩ := hN n hn
  have hρ : 0 < windowScale n := by linarith
  have hρc : (windowScale n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hwi : |w.im| ≤ M := (Complex.abs_im_le_norm w).trans (window_closedBall_norm hw)
  have hwr : |w.re| ≤ M := (Complex.abs_re_le_norm w).trans (window_closedBall_norm hw)
  have hsM : s ≤ Real.log (windowScale n) / 2 + M := by
    have hh := hs.2
    unfold windowLength at hh
    linarith [abs_le.mp hwr]
  have he : (windowStart n w - (s : ℂ)) / (windowScale n : ℂ) + I =
      ((w.im : ℂ) * I - (s : ℂ)) / (windowScale n : ℂ) := by
    unfold windowStart
    push_cast
    field_simp
    ring
  have hnorm : ‖(windowStart n w - (s : ℂ)) / (windowScale n : ℂ) + I‖ ≤
      (Real.log (windowScale n) / 2 + 2 * M) / windowScale n := by
    rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    apply div_le_div_of_nonneg_right _ hρ.le
    calc
      _ ≤ ‖(w.im : ℂ) * I‖ + ‖(s : ℂ)‖ := norm_sub_le _ _
      _ = |w.im| + s := by simp [abs_of_nonneg hs.1]
      _ ≤ _ := by linarith
  have him : (windowStart n w - (s : ℂ)).im = -windowScale n + w.im := by
    simp [windowStart]
  refine ⟨hρ, hnorm.trans_lt hsmall, ?_, ?_⟩
  · have hh := Complex.abs_im_le_norm (windowStart n w - (s : ℂ))
    rw [him] at hh
    have hn : -windowScale n + w.im ≤ 0 := by linarith [le_abs_self w.im]
    rw [abs_of_nonpos hn] at hh
    linarith [le_abs_self w.im]
  · rw [him]
    linarith [le_abs_self w.im]

/-- The actual, rather than just limiting, phase stays uniformly away
from the pole twelve throughout each sufficiently late horizontal window. -/
theorem actual_window_profile_geometry :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ w ∈ closedBall entryCenter δ, ∀ s ∈ Icc (0 : ℝ) (windowLength n w),
        0 < windowScale n ∧
        windowScale n / 2 ≤ ‖windowStart n w - (s : ℂ)‖ ∧
        (windowStart n w - (s : ℂ)).im < 0 ∧
        (entrancePhase (windowStart n w - (s : ℂ))).re ≤ 0 ∧
        ‖entrancePhase (windowStart n w - (s : ℂ))‖ ≤
          32 * Real.exp (s - windowLength n w) := by
  obtain ⟨δ, hδ, hphase⟩ := actual_center_profile_disk
  obtain ⟨η, hη, hb⟩ := Metric.continuousAt_iff.mp
    windowNormalizer_continuousAt (1 / 16) (by norm_num)
  obtain ⟨N, hN⟩ := window_normalized_direction δ η hδ hη
  refine ⟨δ, hδ, N, ?_⟩
  intro n hn w hw s hs
  obtain ⟨hρ, hu, hz, him⟩ := hN n hn w hw s hs
  let z := windowStart n w - (s : ℂ)
  let a := Real.exp (s - windowLength n w)
  let θ := windowPhase w
  let U := windowNormalizer (z / (windowScale n : ℂ))
  have hU : ‖U - 1‖ < 1 / 16 := by
    have hh := hb (show dist (z / (windowScale n : ℂ)) (-I) < η by
      simpa [dist_eq_norm, sub_neg_eq_add, z] using hu)
    simpa [dist_eq_norm, windowNormalizer_at_base, U] using hh
  have ha : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.2])
  have hθ := hphase w hw
  have hz0 : z ≠ 0 := by
    intro h
    have hh : z.im < 0 := him
    rw [h] at hh
    norm_num at hh
  have he : entrancePhase z = (a : ℂ) * θ * U :=
    actual_horizontal_phase_factor n w s hρ hz0
  have hdiff : ‖entrancePhase z - (a : ℂ) * θ‖ ≤ (3 / 2 : ℝ) * a := by
    rw [he, show (a : ℂ) * θ * U - (a : ℂ) * θ =
      ((a : ℂ) * θ) * (U - 1) by ring, norm_mul, norm_mul,
      Complex.norm_of_nonneg ha.le]
    have hh := mul_le_mul_of_nonneg_left hU.le (mul_nonneg ha.le (norm_nonneg θ))
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hθ.2)]
  refine ⟨hρ, hz, him, ?_, ?_⟩
  · have hr := Complex.re_le_norm (entrancePhase z - (a : ℂ) * θ)
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hr
    have hmul : a * θ.re ≤ -3 * a := by nlinarith [hθ.1]
    nlinarith
  · have hh := norm_add_le (entrancePhase z - (a : ℂ) * θ) ((a : ℂ) * θ)
    rw [sub_add_cancel, norm_mul, Complex.norm_of_nonneg ha.le] at hh
    change ‖entrancePhase z‖ ≤ 32 * a
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hθ.2)]

/-- A deliberately coarse inverse-coordinate bound for the full original
forced residual. In particular the 392/625 forcing is not dropped. -/
lemma entrance_residual_bound {z : ℂ} {ρ : ℝ} (hρ : 16 ≤ ρ)
    (hz : z ∈ slitPlane) (hn : ρ / 2 ≤ ‖z‖)
    (hphase : (entrancePhase z).re ≤ 0) (hb : ‖entrancePhase z‖ ≤ 32) :
    ‖nativeResidual entranceModel z‖ ≤ 4096 / ρ := by
  have hρp : 0 < ρ := by linarith
  have hzp : 0 < ‖z‖ := by linarith
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have hd2 := entranceProfileD2_norm_le hphase hb
  have hm : ‖entranceModel z‖ ≤ 32 := (entranceProfile_norm_le hphase).trans hb
  have hsq : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith
  have hfour : ‖z‖ ≤ ‖z‖ ^ 4 := by nlinarith [sq_nonneg (‖z‖ ^ 2 - 1)]
  have hfirst : ‖entrancePhase z ^ 2 * entranceProfileD2 (entrancePhase z) / z‖ ≤
      2048 / ρ := by
    rw [norm_div, norm_mul, norm_pow]
    calc
      _ ≤ 1024 / ‖z‖ := by gcongr; nlinarith [norm_nonneg (entrancePhase z)]
      _ ≤ 1024 / (ρ / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hn
      _ = _ := by ring
  have hnum : ‖entranceModel z + entranceModel z ^ 2 / 2‖ ≤ 544 := by
    calc
      _ ≤ ‖entranceModel z‖ + ‖entranceModel z ^ 2 / 2‖ := norm_add_le _ _
      _ = ‖entranceModel z‖ + ‖entranceModel z‖ ^ 2 / 2 := by norm_num [norm_div]
      _ ≤ _ := by nlinarith [norm_nonneg (entranceModel z)]
  have hsecond : ‖(entranceModel z + entranceModel z ^ 2 / 2) / (4 * z ^ 2)‖ ≤
      272 / ρ := by
    rw [norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
    calc
      _ ≤ 544 / (4 * ‖z‖) := by gcongr
      _ = 136 / ‖z‖ := by ring
      _ ≤ 136 / (ρ / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hn
      _ = _ := by ring
  have hthird : ‖(392 / 625 : ℂ) / z ^ 4‖ ≤ 2 / ρ := by
    norm_num only [norm_div, norm_pow, Complex.norm_ofNat]
    calc
      _ ≤ 1 / ‖z‖ := by gcongr; norm_num
      _ ≤ 1 / (ρ / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hn
      _ = _ := by ring
  rw [entranceModel_native_residual hz (phase_ne_twelve_of_re hphase)]
  calc
    _ ≤ ‖entrancePhase z ^ 2 * entranceProfileD2 (entrancePhase z) / z‖ +
        ‖(entranceModel z + entranceModel z ^ 2 / 2) / (4 * z ^ 2)‖ +
        ‖(392 / 625 : ℂ) / z ^ 4‖  := by
          apply (norm_sub_le _ _).trans
          gcongr
          exact norm_add_le _ _
    _ ≤ 2048 / ρ + 272 / ρ + 2 / ρ := by gcongr
    _ = 2322 / ρ := by ring
    _ ≤ 4096 / ρ := div_le_div_of_nonneg_right (by norm_num) hρp.le

lemma entranceProfile_small_error {q : ℂ} (hq : q.re ≤ 0) (hn : ‖q‖ ≤ 1) :
    ‖entranceProfile q - q‖ ≤ ‖q‖ ^ 2 ∧
      ‖entranceProfileD1 q - 1‖ ≤ ‖q‖ := by
  have hq12 := phase_ne_twelve_of_re hq
  have hv := profile_denominator_lower hq
  have hv2 : (12 : ℝ) ^ 2 ≤ ‖q - 12‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hv 2
  have hv3 : (12 : ℝ) ^ 3 ≤ ‖q - 12‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hv 3
  have h0 : entranceProfile q - q = q ^ 2 * (24 - q) / (q - 12) ^ 2 := by
    unfold entranceProfile
    field_simp [sub_ne_zero.mpr hq12]
    ring
  have h1 : entranceProfileD1 q - 1 =
      -q * (q ^ 2 - 36 * q + 576) / (q - 12) ^ 3 := by
    unfold entranceProfileD1
    field_simp [sub_ne_zero.mpr hq12]
    ring
  constructor
  · rw [h0, norm_div, norm_mul, norm_pow, norm_pow]
    have hnum : ‖24 - q‖ ≤ 25 := by
      have hh := norm_sub_le (24 : ℂ) q
      norm_num at hh
      linarith
    apply (div_le_iff₀ (by positivity : 0 < ‖q - 12‖ ^ 2)).mpr
    nlinarith [mul_nonneg (sq_nonneg ‖q‖) (sub_nonneg.mpr hnum),
      mul_nonneg (sq_nonneg ‖q‖) (sub_nonneg.mpr hv2)]
  · rw [h1, norm_div, norm_mul, norm_neg, norm_pow]
    have hnum : ‖q ^ 2 - 36 * q + 576‖ ≤ 613 := by
      calc
        _ ≤ ‖q ^ 2 - 36 * q‖ + ‖(576 : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖q ^ 2‖ + ‖36 * q‖ + ‖(576 : ℂ)‖ := by gcongr; exact norm_sub_le _ _
        _ = ‖q‖ ^ 2 + 36 * ‖q‖ + 576 := by norm_num [norm_mul]
        _ ≤ _ := by nlinarith [norm_nonneg q]
    apply (div_le_iff₀ (by positivity : 0 < ‖q - 12‖ ^ 3)).mpr
    nlinarith [norm_nonneg q, mul_nonneg (norm_nonneg q) (sub_nonneg.mpr hnum),
      mul_nonneg (norm_nonneg q) (sub_nonneg.mpr hv3)]

/-- The proved absolute linear-mode initial error gives an absolute
profile initial error of the same inverse-time order, for the actual solution. -/
lemma actual_negative_profile_initial {t C : ℝ} (ht : 1 ≤ t) (hC : 0 ≤ C)
    (hmu : ‖nativeStokesMultiplier‖ ^ 2 ≤ t)
    (ha : AnalyticAt ℂ (actualNativeSolution .upper) (-(t : ℂ) * I))
    (hphase : (entrancePhase (-(t : ℂ) * I)).re ≤ 0)
    (h0 : ‖actualNativeSolution .upper (-(t : ℂ) * I) -
      nativeStokesMultiplier * nativeGauge (-(t : ℂ) * I)‖ ≤ C / t)
    (h1 : ‖deriv (actualNativeSolution .upper) (-(t : ℂ) * I) +
      nativeStokesMultiplier * nativeGauge (-(t : ℂ) * I)‖ ≤ C / t) :
    ‖actualReverseErrorJet (-(t : ℂ) * I) 0‖ ≤
      (C + ‖nativeStokesMultiplier‖ ^ 2 + 2) / t := by
  let z := -(t : ℂ) * I
  let q := entrancePhase z
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hz : z ∈ slitPlane := entry_negative_point_slit ht0
  have hzn : ‖z‖ = t := by simp [z, abs_of_pos ht0]
  have hqnorm : ‖q‖ = ‖nativeStokesMultiplier‖ / Real.sqrt t := by
    change ‖nativeStokesMultiplier * nativeGauge (-(t : ℂ) * I)‖ = _
    rw [norm_mul, entryGauge_negative_norm ht0]
    ring
  have hq2 : ‖q‖ ^ 2 = ‖nativeStokesMultiplier‖ ^ 2 / t := by
    rw [hqnorm, div_pow, Real.sq_sqrt ht0.le]
  have hq1 : ‖q‖ ≤ 1 := by
    have h2 : ‖q‖ ^ 2 ≤ 1 := by rw [hq2]; exact (div_le_one ht0).mpr hmu
    nlinarith [norm_nonneg q]
  have hqe := entranceProfile_small_error hphase hq1
  have hq12 := phase_ne_twelve_of_re hphase
  have hm := entranceModel_analyticAt hz hq12
  have hmd := (entranceModel_hasDerivAt hz hq12).deriv
  have hLp : ‖nativeLogDerivative z + 1‖ = 1 / (2 * t) := by
    have he : nativeLogDerivative z + 1 = -(1 / (2 * z)) := by
      unfold nativeLogDerivative
      ring
    rw [he, norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat, hzn]
  have hme : ‖deriv entranceModel z + q‖ ≤
      (‖nativeStokesMultiplier‖ ^ 2 + 2) / t := by
    have he : deriv entranceModel z + q =
        -q * (entranceProfileD1 q - 1) +
          q * entranceProfileD1 q * (nativeLogDerivative z + 1) := by
      rw [hmd]
      dsimp [q]
      ring
    rw [he]
    calc
      _ ≤ ‖-q * (entranceProfileD1 q - 1)‖ +
          ‖q * entranceProfileD1 q * (nativeLogDerivative z + 1)‖ := norm_add_le _ _
      _ = ‖q‖ * ‖entranceProfileD1 q - 1‖ +
          ‖q‖ * ‖entranceProfileD1 q‖ * (1 / (2 * t)) := by
        rw [norm_mul, norm_mul, norm_mul, norm_neg, hLp]
      _ ≤ ‖q‖ ^ 2 + 1 * 4 * (1 / (2 * t)) := by
        gcongr
        · nlinarith [mul_nonneg (norm_nonneg q) (sub_nonneg.mpr hqe.2)]
        · exact entranceProfileD1_norm_le hphase (by linarith)
      _ = _ := by rw [hq2]; ring
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · simp only [actualReverseErrorJet, Complex.ofReal_zero, sub_zero]
    change ‖actualEntranceError z‖ ≤ _
    have he : actualEntranceError z =
        (actualNativeSolution .upper z - q) - (entranceProfile q - q) := by
      unfold actualEntranceError entranceModel q
      ring
    rw [he]
    calc
      _ ≤ ‖actualNativeSolution .upper z - q‖ + ‖entranceProfile q - q‖ := norm_sub_le _ _
      _ ≤ C / t + ‖q‖ ^ 2 := add_le_add h0 hqe.1
      _ ≤ _ := by rw [hq2]; field_simp; nlinarith
  · simp only [actualReverseErrorJet, Complex.ofReal_zero, sub_zero]
    change ‖deriv actualEntranceError z‖ ≤ _
    have hd : deriv actualEntranceError z =
        deriv (actualNativeSolution .upper) z - deriv entranceModel z :=
      deriv_sub ha.differentiableAt hm.differentiableAt
    rw [hd]
    have he : deriv (actualNativeSolution .upper) z - deriv entranceModel z =
        (deriv (actualNativeSolution .upper) z + q) - (deriv entranceModel z + q) := by ring
    rw [he]
    calc
      _ ≤ ‖deriv (actualNativeSolution .upper) z + q‖ + ‖deriv entranceModel z + q‖ :=
        norm_sub_le _ _
      _ ≤ C / t + (‖nativeStokesMultiplier‖ ^ 2 + 2) / t := add_le_add h1 hme
      _ = _ := by ring

/-- Genuine uniform continuation and 0,1-error control for the same
actual upper PI solution over the entire logarithmic horizontal windows.
All prescribed profile and residual bounds are supplied by preceding proofs. -/
theorem actual_logarithmic_window_control :
    ∃ δ : ℝ, 0 < δ ∧ ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ w ∈ closedBall entryCenter δ,
        0 ≤ windowLength n w ∧ ∀ s ∈ Icc (0 : ℝ) (windowLength n w),
          AnalyticAt ℂ (actualNativeSolution .upper) (windowStart n w - (s : ℂ)) ∧
            ‖actualReverseErrorJet (windowStart n w) s‖ ≤ b n := by
  obtain ⟨δ, hδ, N₀, hgeom⟩ := actual_window_profile_geometry
  obtain ⟨C₀, T, hC₀, hT, hinitial⟩ := actual_negative_initial_linear_jet
  let M := ‖entryCenter‖ + δ
  let C := 2 * (C₀ + ‖nativeStokesMultiplier‖ ^ 2 + 2) + 16 * 4096 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hCR : 16 * (4096 : ℝ) < C := by dsimp [C]; nlinarith [sq_nonneg ‖nativeStokesMultiplier‖]
  obtain ⟨b, hb, N₁, hbudget⟩ := window_scalar_budget C 32 δ hC.le hδ
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hb.eventually_lt_const (by norm_num : (0 : ℝ) < 1))
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
    (windowScale_tendsto.eventually_ge_atTop
      (2 * (T + ‖nativeStokesMultiplier‖ ^ 2 + M + 16)))
  refine ⟨δ, hδ, b, hb, max (max N₀ N₁) (max N₂ N₃), ?_⟩
  intro n hn w hw
  have hn₀ : N₀ ≤ n := (le_max_left N₀ N₁).trans ((le_max_left _ _).trans hn)
  have hn₁ : N₁ ≤ n := (le_max_right N₀ N₁).trans ((le_max_left _ _).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_left N₂ N₃).trans ((le_max_right _ _).trans hn)
  have hn₃ : N₃ ≤ n := (le_max_right N₂ N₃).trans ((le_max_right _ _).trans hn)
  obtain ⟨hL, hbound⟩ := hbudget n hn₁ w hw
  have hM : 0 < M := by dsimp [M]; positivity
  have hwi : |w.im| ≤ M := (Complex.abs_im_le_norm w).trans (window_closedBall_norm hw)
  have hlarge := hN₃ n hn₃
  have hρ : 16 ≤ windowScale n := by nlinarith [sq_nonneg ‖nativeStokesMultiplier‖]
  let t := windowScale n - w.im
  have htT : T ≤ t := by
    dsimp [t]
    nlinarith [le_abs_self w.im, sq_nonneg ‖nativeStokesMultiplier‖]
  have ht : 1 ≤ t := hT.le.trans htT
  have htmu : ‖nativeStokesMultiplier‖ ^ 2 ≤ t := by
    dsimp [t]
    nlinarith [le_abs_self w.im]
  have htρ : windowScale n / 2 ≤ t := by
    dsimp [t]
    nlinarith [le_abs_self w.im, sq_nonneg ‖nativeStokesMultiplier‖]
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hρ0 : 0 < windowScale n := by linarith
  have hstart : -(t : ℂ) * I = windowStart n w := by
    unfold windowStart t
    push_cast
    ring
  have hg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (windowLength n w)) := hgeom n hn₀ w hw s hs
  have hzero := hg 0 ⟨le_rfl, hL⟩
  simp only [Complex.ofReal_zero, sub_zero] at hzero
  have hi := actual_negative_profile_initial ht hC₀.le htmu (hinitial t htT).1
    (by rw [hstart]; exact hzero.2.2.2.1) (hinitial t htT).2.1 (hinitial t htT).2.2
  rw [hstart] at hi
  have hic : ‖actualReverseErrorJet (windowStart n w) 0‖ ≤ C / windowScale n := by
    apply hi.trans
    calc
      _ ≤ (C₀ + ‖nativeStokesMultiplier‖ ^ 2 + 2) / (windowScale n / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) htρ
      _ = (2 * (C₀ + ‖nativeStokesMultiplier‖ ^ 2 + 2)) / windowScale n := by ring
      _ ≤ _ := by apply div_le_div_of_nonneg_right _ hρ0.le; dsimp [C]; linarith
  have hslit (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (windowLength n w)) :
      (windowStart n w - (s : ℂ)) / (PainleveNativeActual.action : ℂ) ∈ slitPlane ∧
        windowStart n w - (s : ℂ) ∈ slitPlane := by
    have hh := (hg s hs).2.2.1
    constructor
    · right
      rw [Complex.div_ofReal_im]
      exact div_ne_zero hh.ne PainleveNativeActual.action_pos.ne'
    · exact Or.inr hh.ne
  have hc := actual_upper_horizontal_control (windowStart n w) hL hρ
    (by norm_num : (0 : ℝ) ≤ 32) (by norm_num : (0 : ℝ) ≤ 4096) hCR hC
    (fun s hs => ⟨(hslit s hs).1, (hslit s hs).2,
      phase_ne_twelve_of_re (hg s hs).2.2.2.1⟩)
    (fun s hs => (hg s hs).2.1)
    (fun s hs => (entranceProfile_norm_le (hg s hs).2.2.2.1).trans (hg s hs).2.2.2.2)
    (fun s hs => entrance_residual_bound hρ (hslit s hs).2 (hg s hs).2.1
      (hg s hs).2.2.2.1 ((hg s hs).2.2.2.2.trans (by
        have he : Real.exp (s - windowLength n w) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [hs.2])
        nlinarith)))
    (by rw [← hstart]; exact (hinitial t htT).1) hic (hbound.trans_lt (hN₂ n hn₂))
  exact ⟨hL, fun s hs => ⟨(hc s hs).1, (hc s hs).2.trans hbound⟩⟩

lemma profile_pair_lipschitz {q θ : ℂ} (hq : q.re ≤ 0) (hθ : θ.re ≤ 0)
    (hqn : ‖q‖ ≤ 32) (hθn : ‖θ‖ ≤ 32) :
    ‖entranceProfile q - entranceProfile θ‖ ≤ 4 * ‖q - θ‖ ∧
      ‖-q * entranceProfileD1 q - -θ * entranceProfileD1 θ‖ ≤ 36 * ‖q - θ‖ := by
  let S : Set ℂ := {q : ℂ | q.re ≤ 0} ∩ closedBall 0 32
  have hS : Convex ℝ S := (convex_halfSpace_re_le 0).inter (convex_closedBall 0 32)
  have hqS : q ∈ S := ⟨hq, by simpa [mem_closedBall, dist_eq_norm] using hqn⟩
  have hθS : θ ∈ S := ⟨hθ, by simpa [mem_closedBall, dist_eq_norm] using hθn⟩
  have hnorm (z : ℂ) (hz : z ∈ S) : ‖z‖ ≤ 32 := by
    simpa only [mem_closedBall, dist_zero_right] using hz.2
  constructor
  · exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (entranceProfile_hasDerivAt (phase_ne_twelve_of_re hz.1)).hasDerivWithinAt)
      (fun z hz => entranceProfileD1_norm_le hz.1 (hnorm z hz)) hS hθS hqS
  · have hd (z : ℂ) (hz : z ∈ S) := (hasDerivAt_id z).neg.mul
      (entranceProfileD1_hasDerivAt (phase_ne_twelve_of_re hz.1))
    have hb (z : ℂ) (hz : z ∈ S) :
        ‖-1 * entranceProfileD1 z + -z * entranceProfileD2 z‖ ≤ 36 := by
      calc
        _ ≤ ‖-1 * entranceProfileD1 z‖ + ‖-z * entranceProfileD2 z‖ := norm_add_le _ _
        _ = ‖entranceProfileD1 z‖ + ‖z‖ * ‖entranceProfileD2 z‖ := by
          simp only [norm_mul, norm_neg, norm_one, one_mul]
        _ ≤ 4 + 32 * 1 := by
          gcongr
          · exact entranceProfileD1_norm_le hz.1 (hnorm z hz)
          · exact hnorm z hz
          · exact entranceProfileD2_norm_le hz.1 (hnorm z hz)
        _ = 36 := by norm_num
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hd z hz).hasDerivWithinAt) hb hS hθS hqS

/-- Principal-branch phase matching at the true window endpoints is
uniform in w, with its ordinary lower-half-plane chart recorded. -/
lemma window_endpoint_phase_matching (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε)
    (hθ : ∀ w ∈ closedBall entryCenter δ, ‖windowPhase w‖ ≤ 24) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ w ∈ closedBall entryCenter δ,
      0 ≤ windowLength n w ∧ 0 < windowScale n ∧
        windowScale n / 2 ≤ ‖windowPoint n w‖ ∧ (windowPoint n w).im < 0 ∧
        ‖entrancePhase (windowPoint n w) - windowPhase w‖ < ε := by
  obtain ⟨η, hη, hb⟩ := Metric.continuousAt_iff.mp windowNormalizer_continuousAt
    (ε / 25) (by positivity)
  obtain ⟨N₀, hN₀⟩ := window_normalized_direction δ η hδ hη
  obtain ⟨b, _, N₁, hN₁⟩ := window_scalar_budget 0 0 δ le_rfl hδ
  refine ⟨max N₀ N₁, ?_⟩
  intro n hn w hw
  have hL := (hN₁ n ((le_max_right _ _).trans hn) w hw).1
  have hg := hN₀ n ((le_max_left _ _).trans hn) w hw
    (windowLength n w) ⟨hL, le_rfl⟩
  rw [window_endpoint] at hg
  obtain ⟨hρ, hu, hz, him⟩ := hg
  have hz0 : windowPoint n w ≠ 0 := by
    intro h
    rw [h] at him
    norm_num at him
  have hf := actual_horizontal_phase_factor n w (windowLength n w) hρ
    (by rw [window_endpoint]; exact hz0)
  simp only [sub_self, Real.exp_zero, Complex.ofReal_one, one_mul, window_endpoint] at hf
  have hU := hb (show dist (windowPoint n w / (windowScale n : ℂ)) (-I) < η by
    simpa [dist_eq_norm, sub_neg_eq_add] using hu)
  rw [dist_eq_norm, windowNormalizer_at_base] at hU
  refine ⟨hL, hρ, hz, him, ?_⟩
  rw [hf, show windowPhase w * windowNormalizer (windowPoint n w / (windowScale n : ℂ)) -
    windowPhase w = windowPhase w *
      (windowNormalizer (windowPoint n w / (windowScale n : ℂ)) - 1) by ring, norm_mul]
  calc
    _ ≤ 24 * ‖windowNormalizer (windowPoint n w / (windowScale n : ℂ)) - 1‖ := by
      gcongr
      exact hθ w hw
    _ < ε := by linarith

lemma windowPoint_hasDerivAt (n : ℕ) (w : ℂ) :
    HasDerivAt (windowPoint n) 1 w := by
  unfold windowPoint
  simpa using (hasDerivAt_id w).const_add
    (-((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * I -
      ((Real.log (2 * Real.pi * (n : ℝ)) / 2 : ℝ) : ℂ))

/-- A fixed genuine complex disk of the original logarithmic windows is
ordinary analytic for the same actual upper solution. Its values and
ordinary native first derivatives converge uniformly to the prescribed
profile and its true derivative. No lower NativeSmall or tracking input occurs. -/
theorem actual_upper_window_uniform_jet :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ w ∈ closedBall entryCenter δ,
        HasDerivAt windowProfile (windowProfileJet w) w) ∧
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        AnalyticOnNhd ℂ (fun w => actualNativeSolution .upper (windowPoint n w))
          (closedBall entryCenter δ)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ w ∈ closedBall entryCenter δ,
          ‖actualNativeSolution .upper (windowPoint n w) - windowProfile w‖ < ε ∧
          ‖deriv (actualNativeSolution .upper) (windowPoint n w) - windowProfileJet w‖ < ε) := by
  obtain ⟨δ₀, hδ₀, b, hb, N₀, hcontrol⟩ := actual_logarithmic_window_control
  obtain ⟨δ₁, hδ₁, hprofile⟩ := actual_center_profile_disk
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hw₀ {w : ℂ} (hw : w ∈ closedBall entryCenter δ) :
      w ∈ closedBall entryCenter δ₀ := closedBall_subset_closedBall (min_le_left _ _) hw
  have hw₁ {w : ℂ} (hw : w ∈ closedBall entryCenter δ) :
      w ∈ closedBall entryCenter δ₁ := closedBall_subset_closedBall (min_le_right _ _) hw
  have hlim (w : ℂ) (hw : w ∈ closedBall entryCenter δ) := hprofile w (hw₁ hw)
  have hend (n : ℕ) (hn : N₀ ≤ n) (w : ℂ) (hw : w ∈ closedBall entryCenter δ) :
      AnalyticAt ℂ (actualNativeSolution .upper) (windowPoint n w) ∧
        ‖actualEntranceError (windowPoint n w)‖ ≤ b n ∧
        ‖deriv actualEntranceError (windowPoint n w)‖ ≤ b n := by
    have hc := hcontrol n hn w (hw₀ hw)
    have hd := hc.2 (windowLength n w) ⟨hc.1, le_rfl⟩
    have h0 := (norm_le_pi_norm (actualReverseErrorJet (windowStart n w)
      (windowLength n w)) 0).trans hd.2
    have h1 := (norm_le_pi_norm (actualReverseErrorJet (windowStart n w)
      (windowLength n w)) 1).trans hd.2
    change ‖actualEntranceError (windowStart n w - (windowLength n w : ℂ))‖ ≤ b n at h0
    change ‖deriv actualEntranceError (windowStart n w - (windowLength n w : ℂ))‖ ≤ b n at h1
    rw [window_endpoint] at hd h0 h1
    exact ⟨hd.1, h0, h1⟩
  refine ⟨δ, hδ, (fun w hw => windowProfile_hasDerivAt (by linarith [(hlim w hw).1])),
    ⟨N₀, ?_⟩, ?_⟩
  · intro n hn w hw
    have hX : AnalyticAt ℂ (windowPoint n) w := by unfold windowPoint; fun_prop
    exact (hend n hn w hw).1.comp hX
  · intro ε hε
    let η := min 1 (ε / 200)
    have hη : 0 < η := lt_min (by norm_num) (by positivity)
    obtain ⟨N₁, hN₁⟩ := window_endpoint_phase_matching δ η hδ hη
      (fun w hw => (hlim w hw).2)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (hb.eventually_lt_const (show 0 < ε / 4 by positivity))
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
      (windowScale_tendsto.eventually_gt_atTop (max 1 (512 / ε)))
    refine ⟨max (max N₀ N₁) (max N₂ N₃), ?_⟩
    intro n hn w hw
    have hn₀ : N₀ ≤ n := (le_max_left N₀ N₁).trans ((le_max_left _ _).trans hn)
    have hn₁ : N₁ ≤ n := (le_max_right N₀ N₁).trans ((le_max_left _ _).trans hn)
    have hn₂ : N₂ ≤ n := (le_max_left N₂ N₃).trans ((le_max_right _ _).trans hn)
    have hn₃ : N₃ ≤ n := (le_max_right N₂ N₃).trans ((le_max_right _ _).trans hn)
    obtain ⟨_, hρ, hzn, him, hqdiff⟩ := hN₁ n hn₁ w hw
    have hd := hend n hn₀ w hw
    let z := windowPoint n w
    let q := entrancePhase z
    let θ := windowPhase w
    have hqd1 : ‖q - θ‖ < 1 := hqdiff.trans_le (min_le_left _ _)
    have hqde : ‖q - θ‖ < ε / 200 := hqdiff.trans_le (min_le_right _ _)
    have hqre : q.re ≤ 0 := by
      have hh := Complex.re_le_norm (q - θ)
      simp only [Complex.sub_re] at hh
      linarith [(hlim w hw).1]
    have hqn : ‖q‖ ≤ 32 := by
      have hh := norm_add_le (q - θ) θ
      rw [sub_add_cancel] at hh
      linarith [(hlim w hw).2]
    have hθre : θ.re ≤ 0 := by linarith [(hlim w hw).1]
    have hθn : ‖θ‖ ≤ 32 := by linarith [(hlim w hw).2]
    have hlip := profile_pair_lipschitz hqre hθre hqn hθn
    have hz : z ∈ slitPlane := Or.inr him.ne
    have hm := entranceModel_analyticAt hz (phase_ne_twelve_of_re hqre)
    have hmd := (entranceModel_hasDerivAt hz (phase_ne_twelve_of_re hqre)).deriv
    have hLp : ‖nativeLogDerivative z + 1‖ = 1 / (2 * ‖z‖) := by
      have he : nativeLogDerivative z + 1 = -(1 / (2 * z)) := by
        unfold nativeLogDerivative
        ring
      rw [he, norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat]
    have hnormal : ‖deriv entranceModel z - -q * entranceProfileD1 q‖ ≤
        128 / windowScale n := by
      have he : deriv entranceModel z - -q * entranceProfileD1 q =
          q * entranceProfileD1 q * (nativeLogDerivative z + 1) := by rw [hmd]; ring
      rw [he, norm_mul, norm_mul, hLp]
      calc
        _ ≤ 32 * 4 * (1 / (2 * ‖z‖)) := by
          gcongr
          exact entranceProfileD1_norm_le hqre hqn
        _ = 64 / ‖z‖ := by ring
        _ ≤ 64 / (windowScale n / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hzn
        _ = _ := by ring
    have hρlarge : 512 / ε < windowScale n :=
      (le_max_right 1 (512 / ε)).trans_lt (hN₃ n hn₃)
    have hfrac : 128 / windowScale n < ε / 4 := by
      apply (div_lt_iff₀ hρ).mpr
      have hh := (div_lt_iff₀ hε).mp hρlarge
      nlinarith
    have he0 : ‖actualNativeSolution .upper z - entranceModel z‖ ≤ b n := hd.2.1
    have he1 : ‖deriv (actualNativeSolution .upper) z - deriv entranceModel z‖ ≤ b n := by
      rw [← deriv_sub hd.1.differentiableAt hm.differentiableAt]
      exact hd.2.2
    constructor
    · change ‖actualNativeSolution .upper z - entranceProfile θ‖ < ε
      have hh := norm_add_le (actualNativeSolution .upper z - entranceModel z)
        (entranceModel z - entranceProfile θ)
      rw [sub_add_sub_cancel] at hh
      have hl0 : ‖entranceModel z - entranceProfile θ‖ ≤ 4 * ‖q - θ‖ := hlip.1
      linarith [he0, hl0, hN₂ n hn₂]
    · change ‖deriv (actualNativeSolution .upper) z - -θ * entranceProfileD1 θ‖ < ε
      have hh := norm_add_le (deriv (actualNativeSolution .upper) z - deriv entranceModel z)
        (deriv entranceModel z - -θ * entranceProfileD1 θ)
      rw [sub_add_sub_cancel] at hh
      have hh2 := norm_add_le (deriv entranceModel z - -q * entranceProfileD1 q)
        (-q * entranceProfileD1 q - -θ * entranceProfileD1 θ)
      rw [sub_add_sub_cancel] at hh2
      linarith [he1, hnormal, hlip.2, hN₂ n hn₂]

/-- The native first derivative in the uniform-jet theorem is exactly
the derivative of the composed window function, whose coordinate derivative is one. -/
lemma actual_window_composed_derivative (n : ℕ) (w : ℂ)
    (ha : AnalyticAt ℂ (actualNativeSolution .upper) (windowPoint n w)) :
    deriv (fun v => actualNativeSolution .upper (windowPoint n v)) w =
      deriv (actualNativeSolution .upper) (windowPoint n w) := by
  simpa only [mul_one, Function.comp_def] using
    (ha.differentiableAt.hasDerivAt.comp w (windowPoint_hasDerivAt n w)).deriv

end WP.Analysis.PainleveLogEntrance
