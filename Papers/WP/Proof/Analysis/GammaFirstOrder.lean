import Papers.WP.Proof.Analysis.GammaRatio
import Papers.WP.Proof.Analysis.GammaTaylorBounds
import Papers.WP.Proof.Analysis.GammaDiscreteTail

/-!
# First correction of a fixed-shift Gamma ratio

The leading logarithmic estimate gives a zero limit along `x + n`. The exact
Gamma recurrence, followed by quadratic Taylor expansion of the logarithm,
gives a cubic error for each discrete step after subtracting
`(a-b)*(a+b-1)/(2*x)`. A telescoping estimate then gives a quadratic tail.
The exponential remainder transfers this estimate to the original ratio.

All constants depend only on the two fixed real shifts. No higher-order
Stirling or Binet result is assumed.
-/

noncomputable section
namespace WP.Analysis
open Real Filter
open scoped Topology

/-- The normalized Gamma ratio in logarithmic form. -/
def gammaRatioLog (a b x : ℝ) : ℝ :=
  log (Gamma (x + a)) - log (Gamma (x + b)) - (a - b) * log x

/-- The exact first correction coefficient for a fixed-shift Gamma ratio. -/
def gammaRatioFirstCoeff (a b : ℝ) : ℝ := (a - b) * (a + b - 1) / 2

/-- The logarithmic remainder after removal of the first correction. -/
def gammaRatioLogRemainder (a b x : ℝ) : ℝ :=
  gammaRatioLog a b x - gammaRatioFirstCoeff a b / x

private theorem log_shift_eq (x a : ℝ) (hx : 0 < x) (ha : 0 < x + a) :
    log (x + a) = log x + log (1 + a / x) := by
  have h : 1 + a / x = (x + a) / x := by field_simp
  rw [h, log_div ha.ne' hx.ne']
  ring

/-- The Gamma functional equation gives an exact step for the normalized
logarithmic ratio; this is the source of the higher-order estimate. -/
theorem gammaRatioLog_step (a b x : ℝ) (hx : 0 < x)
    (ha : 0 < x + a) (hb : 0 < x + b) :
    gammaRatioLog a b (x + 1) - gammaRatioLog a b x =
      log (1 + a / x) - log (1 + b / x) - (a - b) * log (1 + 1 / x) := by
  unfold gammaRatioLog
  rw [show x + 1 + a = (x + a) + 1 by ring,
    show x + 1 + b = (x + b) + 1 by ring,
    Gamma_add_one ha.ne', Gamma_add_one hb.ne',
    log_mul ha.ne' (Gamma_pos_of_pos ha).ne',
    log_mul hb.ne' (Gamma_pos_of_pos hb).ne',
    log_shift_eq x a hx ha, log_shift_eq x b hx hb,
    log_shift_eq x 1 hx (by linarith)]
  ring

/-- A constant controlling the cubic error in one recurrence step. -/
def gammaRatioStepBound (a b : ℝ) : ℝ :=
  2 * |a| ^ 3 + 2 * |b| ^ 3 + 2 * |a - b| + |gammaRatioFirstCoeff a b|

/-- Cubic error of one recurrence step after the exact first correction
has been removed. The first two Taylor coefficients cancel algebraically. -/
theorem gammaRatioLogRemainder_step_error (a b x : ℝ)
    (ha : 2 * |a| + 4 ≤ x) (hb : 2 * |b| + 4 ≤ x) :
    |gammaRatioLogRemainder a b (x + 1) - gammaRatioLogRemainder a b x|
      ≤ gammaRatioStepBound a b / x ^ 3 := by
  have hx4 : 4 ≤ x := by linarith [abs_nonneg a]
  have hx0 : 0 < x := by linarith
  have hxa : 0 < x + a := by linarith [neg_abs_le a, abs_nonneg a]
  have hxb : 0 < x + b := by linarith [neg_abs_le b, abs_nonneg b]
  let R (c : ℝ) := log (1 + c / x) - c / x + c ^ 2 / (2 * x ^ 2)
  have hRa : |R a| ≤ 2 * |a| ^ 3 / x ^ 3 :=
    abs_log_one_add_div_sub_quadratic_le x a hx0 (by linarith)
  have hRb : |R b| ≤ 2 * |b| ^ 3 / x ^ 3 :=
    abs_log_one_add_div_sub_quadratic_le x b hx0 (by linarith)
  have hR1 : |R 1| ≤ 2 / x ^ 3 := by
    simpa only [R, abs_one, one_pow, mul_one] using
      abs_log_one_add_div_sub_quadratic_le x 1 hx0 (by norm_num; linarith)
  have hid : gammaRatioLogRemainder a b (x + 1) - gammaRatioLogRemainder a b x =
      R a - R b - (a - b) * R 1 - gammaRatioFirstCoeff a b / (x ^ 2 * (x + 1)) := by
    unfold gammaRatioLogRemainder
    rw [show gammaRatioLog a b (x + 1) - gammaRatioFirstCoeff a b / (x + 1) -
        (gammaRatioLog a b x - gammaRatioFirstCoeff a b / x) =
      (gammaRatioLog a b (x + 1) - gammaRatioLog a b x) -
        gammaRatioFirstCoeff a b / (x + 1) + gammaRatioFirstCoeff a b / x by ring,
      gammaRatioLog_step a b x hx0 hxa hxb]
    dsimp [R, gammaRatioFirstCoeff]
    field_simp
    ring
  have htail : |gammaRatioFirstCoeff a b / (x ^ 2 * (x + 1))| ≤
      |gammaRatioFirstCoeff a b| / x ^ 3 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < x ^ 2 * (x + 1))]
    apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) ?_
    nlinarith [sq_nonneg x]
  rw [hid]
  calc
    _ ≤ |R a| + |R b| + |(a - b) * R 1| +
        |gammaRatioFirstCoeff a b / (x ^ 2 * (x + 1))| :=
      calc
        _ ≤ |R a - R b - (a - b) * R 1| +
            |gammaRatioFirstCoeff a b / (x ^ 2 * (x + 1))| := abs_sub _ _
        _ ≤ (|R a - R b| + |(a - b) * R 1|) +
            |gammaRatioFirstCoeff a b / (x ^ 2 * (x + 1))| :=
          add_le_add (abs_sub _ _) le_rfl
        _ ≤ _ := add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
    _ ≤ 2 * |a| ^ 3 / x ^ 3 + 2 * |b| ^ 3 / x ^ 3 +
        |a - b| * (2 / x ^ 3) + |gammaRatioFirstCoeff a b| / x ^ 3 := by
      rw [abs_mul]
      gcongr
    _ = gammaRatioStepBound a b / x ^ 3 := by unfold gammaRatioStepBound; ring

/-- The leading estimate supplies the zero limit needed for the recurrence
argument; it is not itself used as a second-order bound. -/
theorem gammaRatioLogRemainder_tendsto (a b x : ℝ)
    (ha : 2 * |a| + 4 ≤ x) (hb : 2 * |b| + 4 ≤ x) :
    Tendsto (fun n : ℕ => gammaRatioLogRemainder a b (x + n)) atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ => x + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (x + (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hden
  have hbound : Tendsto (fun n : ℕ => gammaRatioLogBound a b / (x + n))
      atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv] using hinv.const_mul (gammaRatioLogBound a b)
  have hL : Tendsto (fun n : ℕ => gammaRatioLog a b (x + n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) hbound
    exact logGamma_ratio_error (x + n) a b
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hA : Tendsto (fun n : ℕ => gammaRatioFirstCoeff a b / (x + n))
      atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv] using hinv.const_mul (gammaRatioFirstCoeff a b)
  simpa only [gammaRatioLogRemainder, sub_zero] using hL.sub hA

/-- The cubic recurrence error telescopes to a quadratic logarithmic
remainder, uniformly on the positive real axis beyond the shift threshold. -/
theorem gammaRatioLogRemainder_error (a b x : ℝ)
    (ha : 2 * |a| + 4 ≤ x) (hb : 2 * |b| + 4 ≤ x) :
    |gammaRatioLogRemainder a b x| ≤ 2 * gammaRatioStepBound a b / x ^ 2 := by
  have hx : 1 ≤ x := by linarith [abs_nonneg a]
  have hC : 0 ≤ gammaRatioStepBound a b := by
    unfold gammaRatioStepBound
    positivity
  have hlim := gammaRatioLogRemainder_tendsto a b x ha hb
  have hstep : ∀ n : ℕ,
      |gammaRatioLogRemainder a b (x + n) - gammaRatioLogRemainder a b (x + ((n + 1 : ℕ) : ℝ))| ≤
        gammaRatioStepBound a b / (x + n) ^ 3 := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h := gammaRatioLogRemainder_step_error a b (x + n)
      (by linarith) (by linarith)
    simpa only [abs_sub_comm, Nat.cast_add, Nat.cast_one, add_assoc] using h
  simpa only [Nat.cast_zero, add_zero] using
    abs_le_of_tendsto_zero_of_cubic_step (fun n : ℕ => gammaRatioLogRemainder a b (x + n))
      x (gammaRatioStepBound a b) hx hC hlim hstep

/-- Fixed first correction of a Gamma ratio, with a uniform quadratic
remainder for arbitrary fixed real shifts. -/
theorem gamma_ratio_first_correction (a b : ℝ) :
    ∃ C x₀ : ℝ, 0 < C ∧ 0 < x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      |Gamma (x + a) / (Gamma (x + b) * Real.rpow x (a - b)) -
        (1 + (a - b) * (a + b - 1) / (2 * x))| ≤ C / x ^ 2 := by
  let B := gammaRatioLogBound a b
  let K := gammaRatioStepBound a b
  have hB : 0 < B := by dsimp [B, gammaRatioLogBound]; positivity
  have hK : 0 ≤ K := by dsimp [K, gammaRatioStepBound]; positivity
  refine ⟨B ^ 2 + 2 * K + 1, max (max (2 * |a| + 4) (2 * |b| + 4)) B,
    by positivity, hB.trans_le (le_max_right _ _), ?_⟩
  intro x hx
  have ha : 2 * |a| + 4 ≤ x :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hb : 2 * |b| + 4 ≤ x :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hBx : B ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := hB.trans_le hBx
  have hxa : 0 < x + a := by linarith [neg_abs_le a, abs_nonneg a]
  have hxb : 0 < x + b := by linarith [neg_abs_le b, abs_nonneg b]
  have hlog : |gammaRatioLog a b x| ≤ B / x := logGamma_ratio_error x a b ha hb
  have hsmall : |gammaRatioLog a b x| ≤ 1 := hlog.trans ((div_le_one hx0).2 hBx)
  have hexp := Real.abs_exp_sub_one_sub_id_le hsmall
  have hrem := gammaRatioLogRemainder_error a b x ha hb
  have hsq : (gammaRatioLog a b x) ^ 2 ≤ B ^ 2 / x ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (gammaRatioLog a b x)) hlog 2
    simpa only [sq_abs, div_pow] using h
  have hident : Gamma (x + a) / (Gamma (x + b) * Real.rpow x (a - b)) -
      (1 + (a - b) * (a + b - 1) / (2 * x)) =
      (exp (gammaRatioLog a b x) - 1 - gammaRatioLog a b x) +
        gammaRatioLogRemainder a b x := by
    rw [show exp (gammaRatioLog a b x) =
        Gamma (x + a) / (Gamma (x + b) * Real.rpow x (a - b)) from
      exp_logGamma_ratio x a b hx0 hxa hxb]
    unfold gammaRatioLogRemainder gammaRatioFirstCoeff
    ring
  rw [hident]
  calc
    _ ≤ |exp (gammaRatioLog a b x) - 1 - gammaRatioLog a b x| +
        |gammaRatioLogRemainder a b x| := abs_add_le _ _
    _ ≤ B ^ 2 / x ^ 2 + 2 * K / x ^ 2 := add_le_add (hexp.trans hsq) hrem
    _ ≤ (B ^ 2 + 2 * K + 1) / x ^ 2 := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right (by linarith) (by positivity)

end WP.Analysis
