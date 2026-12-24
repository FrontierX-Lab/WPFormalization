import Papers.WP.Proof.Analysis.Painleve.CCH.NativeProfileEnergyPrimitive
import Papers.WP.Proof.Analysis.Painleve.CCH.ActualNativeEntranceSequence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Explicit quantitative same-actual-window bounds. The logarithmic
factor is proved harmless; it is not inferred from an unspecified null sequence. -/
noncomputable section
namespace WP.Analysis.PainleveEntranceEnergy
open Set Filter Complex Metric
open WP.External.PainleveAnalytic
open WP.Analysis.PainleveLogEntrance WP.Analysis.PainleveActualEntry
open WP.Analysis.PainleveBorel WP.Analysis.PainleveNativeActual
open WP.Analysis.PainleveSectorStable WP.Analysis.PainleveOrderedJumpActual
open WP.Analysis.PainleveNativeEnergy
open scoped Topology

def energyWindowRate (n : ℕ) : ℝ := (windowScale n) ^ (-1 / 8 : ℝ)

lemma energyWindowRate_tendsto : Tendsto energyWindowRate atTop (𝓝 0) := by
  change Tendsto (fun n => (windowScale n) ^ (-1 / 8 : ℝ)) atTop (𝓝 0)
  simpa only [neg_div, Function.comp_def] using
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp windowScale_tendsto

lemma log_mul_energyWindowRate_tendsto :
    Tendsto (fun n => Real.log (windowScale n) * energyWindowRate n) atTop (𝓝 0) := by
  have hlo := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)
  have hh := hlo.tendsto_div_nhds_zero.comp windowScale_tendsto
  apply hh.congr'
  filter_upwards [windowScale_tendsto.eventually_ge_atTop 0] with n hn
  dsimp only [Function.comp_def, energyWindowRate]
  rw [show (-1 / 8 : ℝ) = -(1 / 8 : ℝ) by ring, Real.rpow_neg hn, div_eq_mul_inv]

lemma explicit_window_budget (C K δ : ℝ) (hC : 0 < C) (_hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ w ∈ closedBall entryCenter δ,
      0 ≤ windowLength n w ∧
      (C / windowScale n) * Real.exp ((7 / 4 : ℝ) * windowLength n w + K) ≤
        B * energyWindowRate n := by
  let M := ‖entryCenter‖ + δ
  let B := C * Real.exp ((7 / 4 : ℝ) * M + K)
  have hlog := Real.tendsto_log_atTop.comp windowScale_tendsto
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((windowScale_tendsto.eventually_ge_atTop 1).and (hlog.eventually_ge_atTop (2 * M)))
  refine ⟨B, by dsimp [B]; positivity, N, ?_⟩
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
        Real.exp ((7 / 4 : ℝ) * (Real.log (windowScale n) / 2 + M) + K) := by gcongr
    _ = B * energyWindowRate n := logarithmic_budget_identity hρ

/-- Every quantitative hypothesis is supplied for the same actual upper
solution, uniformly on an actual fixed disk and the entire horizontal segment. -/
theorem actual_window_energy_inputs :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ w ∈ closedBall entryCenter δ,
        0 ≤ windowLength n w ∧
        windowLength n w ≤ Real.log (windowScale n) / 2 + ‖entryCenter‖ + δ ∧
        16 ≤ windowScale n ∧ ∀ u ∈ Icc (0 : ℝ) (windowLength n w),
          AnalyticAt ℂ (actualNativeSolution .upper) (windowStart n w - (u : ℂ)) ∧
          ‖actualReverseErrorJet (windowStart n w) u‖ ≤ B * energyWindowRate n ∧
          windowScale n / 2 ≤ ‖windowStart n w - (u : ℂ)‖ ∧
          (windowStart n w - (u : ℂ)) / (PainleveNativeActual.action : ℂ) ∈ slitPlane ∧
          windowStart n w - (u : ℂ) ∈ slitPlane ∧
          (entrancePhase (windowStart n w - (u : ℂ))).re ≤ 0 ∧
          ‖entrancePhase (windowStart n w - (u : ℂ))‖ ≤ 32 := by
  obtain ⟨δ, hδ, N₀, hgeom⟩ := actual_window_profile_geometry
  obtain ⟨C₀, T, hC₀, hT, hinitial⟩ := actual_negative_initial_linear_jet
  let M := ‖entryCenter‖ + δ
  let C := 2 * (C₀ + ‖nativeStokesMultiplier‖ ^ 2 + 2) + 16 * 4096 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hCR : 16 * (4096 : ℝ) < C := by dsimp [C]; nlinarith [sq_nonneg ‖nativeStokesMultiplier‖]
  obtain ⟨B, hB, N₁, hbudget⟩ := explicit_window_budget C 32 δ hC hδ
  have hb : Tendsto (fun n => B * energyWindowRate n) atTop (𝓝 0) := by
    simpa only [mul_zero] using energyWindowRate_tendsto.const_mul B
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hb.eventually_lt_const (by norm_num : (0 : ℝ) < 1))
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
    (windowScale_tendsto.eventually_ge_atTop
      (2 * (T + ‖nativeStokesMultiplier‖ ^ 2 + M + 16)))
  refine ⟨δ, B, hδ, hB, max (max N₀ N₁) (max N₂ N₃), ?_⟩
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
  have hwr := (Complex.abs_re_le_norm w).trans (window_closedBall_norm hw)
  have hLi : windowLength n w ≤ Real.log (windowScale n) / 2 + ‖entryCenter‖ + δ := by
    unfold windowLength
    linarith [abs_le.mp hwr]
  refine ⟨hL, hLi, hρ, ?_⟩
  intro u hu
  have hq : ‖entrancePhase (windowStart n w - (u : ℂ))‖ ≤ 32 := by
    apply (hg u hu).2.2.2.2.trans
    have he : Real.exp (u - windowLength n w) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [hu.2])
    nlinarith
  exact ⟨(hc u hu).1, (hc u hu).2.trans hbound, (hg u hu).2.1,
    (hslit u hu).1, (hslit u hu).2, (hg u hu).2.2.2.1, hq⟩

lemma energy_of_linear_jet {h v q : ℂ} {t C M : ℝ} (ht : 1 ≤ t)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hq : ‖q‖ ≤ M / Real.sqrt t)
    (hh : ‖h - q‖ ≤ C / t) (hv : ‖v + q‖ ≤ C / t) :
    ‖nativeEnergyPolynomial h v‖ ≤
      (4 * C * (M + C) + (M + C) ^ 3) / (t * Real.sqrt t) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hs1 : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt ht
  have hst : Real.sqrt t ≤ t := by nlinarith [Real.sq_sqrt ht0.le]
  let A := M + C
  have hAp : 0 ≤ A := add_nonneg hM hC
  have hct : C / t ≤ C / Real.sqrt t := div_le_div_of_nonneg_left hC hs hst
  have hhn : ‖h‖ ≤ A / Real.sqrt t := by
    have ha := norm_add_le (h - q) q
    rw [sub_add_cancel] at ha
    dsimp [A]
    rw [add_div]
    linarith
  have hvn : ‖v‖ ≤ A / Real.sqrt t := by
    have ha := norm_sub_le (v + q) q
    rw [add_sub_cancel_right] at ha
    dsimp [A]
    rw [add_div]
    linarith
  have hplus : ‖v + h‖ ≤ 2 * C / t := by
    have ha := norm_add_le (v + q) (h - q)
    rw [add_add_sub_cancel] at ha
    rw [show 2 * C / t = C / t + C / t by ring]
    linarith
  have hminus : ‖v - h‖ ≤ 2 * A / Real.sqrt t := by
    have ha := norm_sub_le v h
    rw [show 2 * A / Real.sqrt t = A / Real.sqrt t + A / Real.sqrt t by ring]
    linarith
  have he : nativeEnergyPolynomial h v = (v + h) * (v - h) - h ^ 3 / 3 := by
    unfold nativeEnergyPolynomial
    ring
  have hs3 : Real.sqrt t ^ 3 = t * Real.sqrt t := by
    rw [pow_succ, Real.sq_sqrt ht0.le]
  rw [he]
  calc
    _ ≤ ‖(v + h) * (v - h)‖ + ‖h ^ 3 / 3‖ := norm_sub_le _ _
    _ = ‖v + h‖ * ‖v - h‖ + ‖h‖ ^ 3 / 3 := by norm_num [norm_mul, norm_div]
    _ ≤ (2 * C / t) * (2 * A / Real.sqrt t) + (A / Real.sqrt t) ^ 3 / 3 := by gcongr
    _ = (4 * C * A + A ^ 3 / 3) / (t * Real.sqrt t) := by rw [div_pow, hs3]; ring
    _ ≤ (4 * C * A + A ^ 3) / (t * Real.sqrt t) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [pow_nonneg hAp 3]

/-- Initial energy is small on the actual negative imaginary line; it is
derived from the proved absolute C/t ordinary jets, not assumed. -/
theorem actual_negative_initial_energy :
    ∃ C T : ℝ, 0 < C ∧ 1 < T ∧ ∀ t : ℝ, T ≤ t →
      ‖actualNativeEnergy .upper (-(t : ℂ) * I)‖ ≤ C / (t * Real.sqrt t) := by
  obtain ⟨C, T, hC, hT, hb⟩ := actual_negative_initial_linear_jet
  let M := ‖nativeStokesMultiplier‖
  refine ⟨4 * C * (M + C) + (M + C) ^ 3 + 1, T, by positivity, hT, ?_⟩
  intro t ht
  have ht1 : 1 ≤ t := hT.le.trans ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hq : ‖nativeStokesMultiplier * nativeGauge (-(t : ℂ) * I)‖ ≤ M / Real.sqrt t := by
    rw [norm_mul, entryGauge_negative_norm ht0]
    exact le_of_eq (by dsimp [M]; ring)
  have hh := energy_of_linear_jet ht1 hC.le (norm_nonneg nativeStokesMultiplier) hq
    (hb t ht).2.1 (hb t ht).2.2
  apply hh.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

lemma moving_window_scalar_budgets (w : ℕ → ℂ) (hw : Tendsto w atTop (𝓝 entryCenter)) :
    Tendsto (fun n => windowLength n (w n) * energyWindowRate n) atTop (𝓝 0) ∧
    Tendsto (fun n => windowLength n (w n) ^ 2 / windowScale n) atTop (𝓝 0) ∧
    Tendsto (fun n => windowLength n (w n) / windowScale n) atTop (𝓝 0) := by
  have hre : Tendsto (fun n => (w n).re) atTop (𝓝 entryCenter.re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hw
  have hlog : Tendsto (fun n => Real.log (windowScale n) / windowScale n) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero, Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp windowScale_tendsto
  have hlog2 : Tendsto (fun n => Real.log (windowScale n) ^ 2 / windowScale n)
      atTop (𝓝 0) := by
    simpa only [one_mul, add_zero, Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp windowScale_tendsto
  have hi : Tendsto (fun n => (windowScale n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp windowScale_tendsto
  constructor
  · have hh := (log_mul_energyWindowRate_tendsto.div_const 2).sub (hre.mul energyWindowRate_tendsto)
    convert hh using 1
    · ext n
      unfold windowLength
      ring
    · simp
  constructor
  · have hh := ((hlog2.div_const 4).sub (hre.mul hlog)).add ((hre.pow 2).mul hi)
    convert hh using 1
    · ext n
      unfold windowLength
      ring
    · simp
  · have hh := (hlog.div_const 2).sub (hre.mul hi)
    convert hh using 1
    · ext n
      unfold windowLength
      ring
    · simp

end WP.Analysis.PainleveEntranceEnergy
