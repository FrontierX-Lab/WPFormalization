import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Math.Analysis.StirlingBounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-!
# Quantitative Stirling estimates on the positive real axis

The real-variable interpolation is obtained from log-convexity of Gamma.
No project-specific external mathematical assumptions are imported here.
-/

noncomputable section
namespace WP.Analysis
open Real Set

/-- Logarithm of the leading positive-real Stirling expression for Gamma. -/
def logGammaMain (x : ℝ) : ℝ :=
  (x - 1 / 2) * log x - x + log (sqrt (2 * Real.pi))

private theorem logGamma_add_one {x : ℝ} (hx : 0 < x) :
    log (Gamma (x + 1)) = log (Gamma x) + log x := by
  rw [Gamma_add_one hx.ne', log_mul hx.ne' (Gamma_pos_of_pos hx).ne']
  ring

/-- On one unit interval, the logarithm of Gamma lies between the neighboring
integer secants, including the left endpoint. -/
theorem logGamma_unit_bounds (n : ℕ) (hn : 2 ≤ n) (t : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    log (Gamma n) + t * log ((n : ℝ) - 1) ≤ log (Gamma ((n : ℝ) + t)) ∧
      log (Gamma ((n : ℝ) + t)) ≤ log (Gamma n) + t * log n := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  · exact ⟨Real.BohrMollerup.f_add_nat_ge Real.convexOn_log_Gamma
      (fun hy => logGamma_add_one hy) hn ht,
      Real.BohrMollerup.f_add_nat_le Real.convexOn_log_Gamma
      (fun hy => logGamma_add_one hy) (by omega) ht ht1⟩

/-- The elementary Stirling main term differs from its integer tangent by at
most `1/n` throughout the following unit interval. -/
theorem logGammaMain_unit_error (n t : ℝ) (hn : 2 ≤ n)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    |logGammaMain (n + t) - logGammaMain n - t * log n| ≤ 1 / n := by
  have hn0 : 0 < n := by linarith
  have hnt : 0 < n + t := by linarith
  have hratio : 0 < (n + t) / n := div_pos hnt hn0
  have hu := Real.log_le_sub_one_of_pos hratio
  have hl := Real.one_sub_inv_le_log_of_pos hratio
  rw [Real.log_div hnt.ne' hn0.ne'] at hu hl
  have hcoef : 0 ≤ n + t - 1 / 2 := by linarith
  have hu' := mul_le_mul_of_nonneg_left hu hcoef
  have hl' := mul_le_mul_of_nonneg_left hl hcoef
  have hident : logGammaMain (n + t) - logGammaMain n - t * log n =
      (n + t - 1 / 2) * (log (n + t) - log n) - t := by
    unfold logGammaMain
    ring
  rw [hident, abs_le]
  constructor
  · have halg : -(1 / n) ≤ (n + t - 1 / 2) * (1 - ((n + t) / n)⁻¹) - t := by
      rw [inv_div]
      field_simp
      nlinarith
    linarith
  · have halg : (n + t - 1 / 2) * ((n + t) / n - 1) - t ≤ 1 / n := by
      apply (le_div_iff₀ hn0).2
      field_simp
      nlinarith [sq_nonneg t, mul_nonneg ht (sub_nonneg.mpr ht1)]
    linarith

/-- A coarse, uniform error for the unit-interval log-Gamma secant. -/
theorem logGamma_unit_error (n : ℕ) (hn : 2 ≤ n) (t : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    |log (Gamma ((n : ℝ) + t)) - log (Gamma n) - t * log n| ≤ 2 / n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hbounds := logGamma_unit_bounds n hn t ht ht1
  have hlog0 : 0 ≤ log (n : ℝ) - log ((n : ℝ) - 1) := by
    have := Real.log_le_log hn1 (show (n : ℝ) - 1 ≤ n by linarith)
    linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hn0 hn1)
  rw [Real.log_div hn0.ne' hn1.ne'] at hlog
  have hratio : (n : ℝ) / ((n : ℝ) - 1) - 1 ≤ 2 / n := by
    field_simp
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right ht1 hlog0
  rw [one_mul] at hmul
  rw [abs_le]
  constructor
  · linarith
  · have : (0 : ℝ) ≤ 2 / n := by positivity
    linarith

/-- Quantitative log-Stirling interpolation for every point of a unit interval. -/
theorem logGamma_stirling_interval_error (n : ℕ) (hn : 2 ≤ n) (t : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    |log (Gamma ((n : ℝ) + t)) - logGammaMain ((n : ℝ) + t)| ≤ 4 / n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hgamma := logGamma_unit_error n hn t ht ht1
  have hmain := logGammaMain_unit_error n t hn2 ht ht1
  have hinteger := abs_log_gamma_nat_stirling_error_le (n := n) (by omega)
  have hconst : log (sqrt (2 * Real.pi)) = log (2 * Real.pi) / 2 :=
    Real.log_sqrt (by positivity)
  have hinteger' : |log (Gamma n) - logGammaMain n| ≤ 1 / (12 * (n : ℝ)) := by
    simpa only [logGammaMain, hconst] using hinteger
  have hfrac : 1 / (12 * (n : ℝ)) ≤ 1 / n := by
    apply one_div_le_one_div_of_le hn0
    linarith
  rw [abs_le] at hgamma hmain hinteger' ⊢
  simp only [div_eq_mul_inv] at hgamma hmain hinteger' hfrac ⊢
  constructor <;> linarith

/-- A uniform `O(1/x)` logarithmic remainder on the positive real axis. -/
theorem logGamma_stirling_error (x : ℝ) (hx : 2 ≤ x) :
    |log (Gamma x) - logGammaMain x| ≤ 8 / x := by
  have hx0 : 0 < x := by linarith
  let n : ℕ := ⌊x⌋₊
  have hn : 2 ≤ n := (Nat.le_floor_iff hx0.le).2 (by exact_mod_cast hx)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxn : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have h := logGamma_stirling_interval_error n hn (x - n)
    (by linarith) (by linarith)
  rw [add_sub_cancel] at h
  refine h.trans ?_
  apply (div_le_div_iff₀ hn0 hx0).2
  linarith

/-- The chosen logarithmic main term exponentiates to the usual Gamma
Stirling expression, with exactly the normalization used by the paper. -/
theorem exp_logGammaMain (x : ℝ) (hx : 0 < x) :
    exp (logGammaMain x) =
      sqrt (2 * Real.pi) * Real.rpow x (x - 1 / 2) * exp (-x) := by
  unfold logGammaMain
  rw [show (x - 1 / 2) * log x - x + log (sqrt (2 * Real.pi)) =
      (log (sqrt (2 * Real.pi)) + log x * (x - 1 / 2)) + (-x) by ring,
    exp_add, exp_add, exp_log (by positivity), Real.rpow_eq_pow, Real.rpow_def_of_pos hx]

/-- Quantitative positive-real Stirling formula: a concrete constant and
threshold suffice, uniformly for all real `x ≥ 8`. -/
theorem gamma_stirling_relative_error (x : ℝ) (hx : 8 ≤ x) :
    |Gamma x / (sqrt (2 * Real.pi) * Real.rpow x (x - 1 / 2) * exp (-x)) - 1|
      ≤ 16 / x := by
  have hx0 : 0 < x := by linarith
  have hlog := logGamma_stirling_error x (by linarith)
  have hsmall : |log (Gamma x) - logGammaMain x| ≤ 1 :=
    hlog.trans ((div_le_one hx0).2 hx)
  have hexp := Real.abs_exp_sub_one_le hsmall
  rw [exp_sub, exp_log (Gamma_pos_of_pos hx0), exp_logGammaMain x hx0] at hexp
  calc
    _ ≤ 2 * |log (Gamma x) - logGammaMain x| := hexp
    _ ≤ 2 * (8 / x) := mul_le_mul_of_nonneg_left hlog (by norm_num)
    _ = 16 / x := by ring

end WP.Analysis
