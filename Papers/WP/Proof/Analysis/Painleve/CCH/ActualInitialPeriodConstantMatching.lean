import Papers.WP.Proof.Analysis.Painleve.CCH.ActualEntrancePrincipalLogMatching
import Papers.WP.Proof.Analysis.Painleve.GIKM.StokesCoordinateScale

noncomputable section
namespace WP.Analysis.PainleveInitialMatching
open Set Filter Complex
open WP.Analysis.PainleveEntranceEnergy WP.Analysis.PainleveLogEntrance
open WP.Analysis.PainleveActualEntry WP.Analysis.PainleveBorel
open WP.Analysis.PainleveNativeEnergy WP.Analysis.PainleveActualFrobenius
open WP.Analysis.PainleveNativeLowerContour WP.Analysis.PainleveOrderedJumpActual
open WP.Analysis.PainleveGIKMConnection
open scoped Topology

def initialPeriodConstant : ℂ := -12 * entryCenter +
  (5 * entranceEnergyCoefficient / 4) * log (I * entranceEnergyCoefficient) +
  (5 * actualPeriodFiniteCoefficient * entranceEnergyCoefficient / 2) -
  2 * I * (Real.sqrt 3 : ℂ) * (Real.log (2 * Real.pi) : ℂ)

/-- Literal constant printed in (169), transcribed from the rendered primary PDF p30. -/
def paper169Constant : ℂ :=
  12 * log ((1 + I) * ((Real.sqrt 3 : ℂ) + I) / nativeStokesMultiplier) -
  2 * (1 / (Real.sqrt 3 : ℂ) - I) * (5 * (Real.pi : ℂ) + 3 * I) -
  (Real.sqrt 3 : ℂ) * I * (6 * (Real.log 2 : ℂ) + 3 * (Real.log 3 : ℂ) +
    2 * (Real.log 5 : ℂ)) - 3 * (Real.log (100 / 3) : ℂ) -
  2 * (Real.sqrt 3 : ℂ) * I * (Real.log Real.pi : ℂ)

lemma actual_ordered_multiplier_sign :
    nativeStokesMultiplier.re = 0 ∧ 0 < nativeStokesMultiplier.im := by
  have h : nativeStokesMultiplier =
      nativeConnectionExpression PainleveCCHActual.actualCCHLocalS := by
    unfold nativeStokesMultiplier nativeConnectionExpression
    ring
  rw [h]
  exact actual_nativeConnectionExpression_sign

lemma exp_quarter_turn :
    exp ((Real.pi : ℂ) * I / 4) = (Real.sqrt 2 : ℂ) / 2 + (Real.sqrt 2 : ℂ) / 2 * I := by
  rw [show (Real.pi : ℂ) * I / 4 = ((Real.pi / 4 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring

lemma original_center_argument_re_pos :
    0 < (nativeStokesMultiplier * exp ((Real.pi : ℂ) * I / 4) / entryTargetPhase).re := by
  have hμ := actual_ordered_multiplier_sign
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [exp_quarter_turn]
  have hn : 0 < normSq (-1 + (Real.sqrt 3 : ℂ) * I) := by
    apply Complex.normSq_pos.mpr
    intro h
    have hr := congrArg Complex.re h
    norm_num at hr
  simp only [Complex.div_re]
  have hμpos := hμ.2
  suffices 0 < nativeStokesMultiplier.im * (Real.sqrt 2 / 2) * 6 /
      (6 * 6 * normSq (-1 + (Real.sqrt 3 : ℂ) * I)) +
      nativeStokesMultiplier.im * (Real.sqrt 2 / 2) * (6 * Real.sqrt 3) /
      (6 * 6 * normSq (-1 + (Real.sqrt 3 : ℂ) * I)) by
    simpa [entryTargetPhase, hμ.1, Complex.mul_re, Complex.mul_im] using this
  positivity

lemma center_paper_log_identity :
    log ((1 + I) * ((Real.sqrt 3 : ℂ) + I) / nativeStokesMultiplier) =
      (Real.log (Real.sqrt 2 / 6) : ℂ) - entryCenter := by
  let A := nativeStokesMultiplier * exp ((Real.pi : ℂ) * I / 4) / entryTargetPhase
  let B := (1 + I) * ((Real.sqrt 3 : ℂ) + I) / nativeStokesMultiplier
  have hA : A ≠ 0 := div_ne_zero
    (mul_ne_zero nativeStokesMultiplier_ne_zero (Complex.exp_ne_zero _)) entryTargetPhase_ne_zero
  have hprod : A * B = ((Real.sqrt 2 / 6 : ℝ) : ℂ) := by
    dsimp [A, B]
    rw [exp_quarter_turn]
    push_cast
    field_simp [nativeStokesMultiplier_ne_zero, entryTargetPhase_ne_zero]
    unfold entryTargetPhase
    ring_nf
    norm_num [pow_succ, I_sq]
    ring
  have hB : B = ((Real.sqrt 2 / 6 : ℝ) : ℂ) * A⁻¹ := by
    rw [← hprod]
    field_simp
  have hp : 0 < Real.sqrt 2 / 6 := by positivity
  change log B = _
  rw [hB, Complex.log_ofReal_mul hp (inv_ne_zero hA),
    Complex.log_inv A (slitPlane_arg_ne_pi (Or.inl original_center_argument_re_pos))]
  rfl

lemma log_i_energy_coefficient :
    log (I * entranceEnergyCoefficient) =
      (Real.log (16 * Real.sqrt 3 / 5) : ℂ) + (2 * (Real.pi : ℂ) / 3) * I := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have he : I * entranceEnergyCoefficient =
      ((16 * Real.sqrt 3 / 5 : ℝ) : ℂ) * exp (((2 * Real.pi / 3 : ℝ) : ℂ) * I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    unfold entranceEnergyCoefficient
    push_cast
    ring_nf
    rw [I_sq, hs]
    ring
  rw [he, Complex.log_ofReal_mul (by positivity) (Complex.exp_ne_zero _), Complex.log_exp]
  · push_cast
    rfl
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im,
      Complex.I_re, mul_one, mul_zero, add_zero]
    linarith [Real.pi_pos]
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im,
      Complex.I_re, mul_one, mul_zero, add_zero]
    linarith [Real.pi_pos]


lemma elementary_log_sqrt_two :
    Real.log (Real.sqrt 2 / 6) = -Real.log 2 / 2 - Real.log 3 := by
  rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt (by norm_num),
    show Real.log 6 = Real.log 2 + Real.log 3 by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]]
  ring

lemma elementary_log_energy_norm :
    Real.log (16 * Real.sqrt 3 / 5) = 4 * Real.log 2 + Real.log 3 / 2 - Real.log 5 := by
  rw [Real.log_div (by positivity) (by norm_num),
    Real.log_mul (by norm_num) (by positivity), Real.log_sqrt (by norm_num),
    show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
  ring

lemma elementary_log_twentyfour : Real.log 24 = 3 * Real.log 2 + Real.log 3 := by
  rw [show (24 : ℝ) = 2 ^ 3 * 3 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  ring

lemma elementary_log_hundred_thirds :
    Real.log (100 / 3) = 2 * Real.log 2 + 2 * Real.log 5 - Real.log 3 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (100 : ℝ) = (2 * 5) ^ 2 by norm_num,
    Real.log_pow, Real.log_mul (by norm_num) (by norm_num)]
  ring

/-- Exact same principal-branch constant as printed in the primary (169). -/
theorem initialPeriodConstant_eq_paper169 : initialPeriodConstant = paper169Constant := by
  unfold initialPeriodConstant paper169Constant
  rw [center_paper_log_identity, log_i_energy_coefficient, elementary_log_sqrt_two,
    elementary_log_energy_norm, elementary_log_hundred_thirds,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero]
  unfold actualPeriodFiniteCoefficient entranceEnergyCoefficient
  rw [elementary_log_twentyfour]
  push_cast
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs0 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs0]
  ring_nf
  simp only [I_sq, hs]
  ring

/-- Weak o(1) matching, retaining the actual original integer index. -/
theorem actual_initial_period_constant_limit (w : ℕ → ℂ)
    (hw : Tendsto w atTop (𝓝 entryCenter))
    (hroot : ∀ᶠ n : ℕ in atTop, actualNativeSolution .upper (windowPoint n (w n)) = -4) :
    Tendsto (fun n => (5 / 2 : ℂ) * windowPoint n (w n) *
      nativeLowerContourPeriod (initialEnergy w n) - 24 * (Real.pi : ℂ) * I * (n : ℂ) +
      2 * I * (Real.sqrt 3 : ℂ) * (Real.log (n : ℝ) : ℂ)) atTop (𝓝 paper169Constant) := by
  have hh := (((actual_initial_period_weak_expansion w hw hroot).const_mul (5 / 2 : ℂ)).sub
    (hw.const_mul 12)).sub_const
      (2 * I * (Real.sqrt 3 : ℂ) * (Real.log (2 * Real.pi) : ℂ))
  have heq : ((5 / 2 : ℂ) * (entranceEnergyCoefficient / 2 *
      log (I * entranceEnergyCoefficient) +
        actualPeriodFiniteCoefficient * entranceEnergyCoefficient) -
      12 * entryCenter) - 2 * I * (Real.sqrt 3 : ℂ) * (Real.log (2 * Real.pi) : ℂ) =
      paper169Constant := by
    rw [← initialPeriodConstant_eq_paper169]
    unfold initialPeriodConstant
    ring
  rw [heq] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold windowPoint windowScale entranceEnergyCoefficient
  rw [Real.log_mul (mul_ne_zero (by norm_num) Real.pi_ne_zero) hn0]
  push_cast
  ring

/-- One original producer supplies ALL data, including the same roots and Assumption (24). -/
theorem exists_actual_initial_period_matching :
    ∃ w x : ℕ → ℂ, ∃ N₀ : ℕ,
      (∀ n : ℕ, x n = windowPoint n (w n)) ∧
      (∀ n : ℕ, n < N₀ → w n = entryCenter) ∧
      (∀ n : ℕ, N₀ ≤ n →
        AnalyticAt ℂ (actualNativeSolution .upper) (x n) ∧ actualNativeSolution .upper (x n) = -4) ∧
      Tendsto w atTop (𝓝 entryCenter) ∧
      Tendsto (fun n => deriv (actualNativeSolution .upper) (x n))
        atTop (𝓝 PainleveEntranceSequence.entranceSlope) ∧
      Tendsto (fun n => ‖x n‖) atTop atTop ∧
      Tendsto (fun n => x n * actualNativeEnergy .upper (x n))
        atTop (𝓝 entranceEnergyCoefficient) ∧
      Tendsto (fun n => windowScale n * (actualNativeEnergy .upper (x n)).im)
        atTop (𝓝 (24 / 5)) ∧
      (∀ m : ℝ, 0 < m → ∃ N₁ : ℕ, N₀ ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n →
        m < ‖x n‖ ∧ (x n).im < 0 ∧ |(x n).re| < Real.log ‖x n‖ ∧
        0 < (actualNativeEnergy .upper (x n)).im ∧
        1 < ‖x n * actualNativeEnergy .upper (x n)‖ ∧
        ‖x n * actualNativeEnergy .upper (x n)‖ < 10 ∧ actualNativeSolution .upper (x n) = -4) ∧
      Tendsto (fun n => (Real.log (windowScale n) : ℂ) *
        (x n * actualNativeEnergy .upper (x n) - entranceEnergyCoefficient)) atTop (𝓝 0) ∧
      Tendsto (fun n => (5 / 2 : ℂ) * x n *
        nativeLowerContourPeriod (actualNativeEnergy .upper (x n)) -
        24 * (Real.pi : ℂ) * I * (n : ℂ) +
        2 * I * (Real.sqrt 3 : ℂ) * (Real.log (n : ℝ) : ℂ)) atTop (𝓝 paper169Constant) := by
  obtain ⟨w, x, N₀, hx, hfallback, hroot, hw, hd, hnorm, he, him, h24⟩ :=
    exists_actual_entrance_assumption24
  have hr : ∀ᶠ n : ℕ in atTop,
      actualNativeSolution .upper (windowPoint n (w n)) = -4 := by
    filter_upwards [eventually_ge_atTop N₀] with n hn
    rw [← hx n]
    exact (hroot n hn).2
  refine ⟨w, x, N₀, hx, hfallback, hroot, hw, hd, hnorm, he, him, h24, ?_, ?_⟩
  · simpa only [← hx] using actual_root_log_weighted_scaled_energy w hw hr
  · simpa only [initialEnergy, ← hx] using actual_initial_period_constant_limit w hw hr

end WP.Analysis.PainleveInitialMatching
