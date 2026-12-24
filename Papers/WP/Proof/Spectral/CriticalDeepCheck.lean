import Papers.WP.Proof.Spectral.CriticalDeepAbsorption
import Mathlib.Tactic

/-! The complete separate-summand critical deep check. Every estimate is derived
from the existing actual scalar exponent, with no spectral or WP premise. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.CriticalDeepCheck
open Real Set Filter WP.V5.Spectral
open scoped Topology

theorem first_limit (M θ : ℝ) (hθ : θ < 1 / 2) :
    Tendsto
      (fun g : ℝ => M * sqrt g * g ^ θ * (4 * log g + 3 * log 4) / (g * log 64))
      atTop (𝓝 0) := by
  apply (criticalFirstEnvelope_tendsto M θ hθ).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with g hg
  exact criticalFirstEnvelope_eq M θ hg

theorem second_limit (M θ : ℝ) (hM : 1 ≤ M) :
    Tendsto
      (fun g : ℝ => M ^ 2 * (θ * log g + log 2) / log (64 * M * sqrt g))
      atTop (𝓝 (2 * M ^ 2 * θ)) := by
  apply (criticalSecondEnvelope_tendsto M θ).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with g hg
  have hsqrt : 1 ≤ sqrt g := by
    simpa using sqrt_le_sqrt hg.le
  have hS : 1 ≤ M * sqrt g := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hM) (sqrt_nonneg g)]
  simpa only [mul_assoc] using
    criticalSecondEnvelope_eq M θ hg (by linarith) hS

/-- The literal Big-O rate displayed in source J.34, separately from its limit. -/
theorem first_envelope_bigO (M θ : ℝ) (hM : 1 ≤ M) :
    (fun g : ℝ => M * sqrt g * g ^ θ * (4 * log g + 3 * log 4) / (g * log 64))
      =O[atTop] (fun g : ℝ => g ^ (θ - 1 / 2) * log g) := by
  have hM0 : 0 < M := by linarith
  have hL : 0 < log (64 : ℝ) := by linarith [log_sixtyfour_lower]
  have h4 : 0 ≤ log (4 : ℝ) := log_nonneg (by norm_num)
  refine Asymptotics.IsBigO.of_bound (M / log 64 * (4 + 3 * log 4)) ?_
  filter_upwards [eventually_ge_atTop (exp (1 : ℝ))] with g hg
  have hg0 : 0 < g := (exp_pos 1).trans_le hg
  have hlog : 1 ≤ log g := by
    simpa using log_le_log (exp_pos 1) hg
  have hK : 4 * log g + 3 * log 4 ≤ (4 + 3 * log 4) * log g := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlog) h4]
  have he : M * sqrt g * g ^ θ * (4 * log g + 3 * log 4) / (g * log 64) =
      (M / log 64 * g ^ (θ - 1 / 2)) * (4 * log g + 3 * log 4) := by
    rw [← criticalFirstEnvelope_eq M θ hg0]
    rw [show θ - 1 / 2 = -(1 / 2 - θ) by ring, rpow_neg hg0.le]
    dsimp [criticalFirstEnvelope]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), he]
  calc
    _ ≤ (M / log 64 * g ^ (θ - 1 / 2)) * ((4 + 3 * log 4) * log g) :=
      mul_le_mul_of_nonneg_left hK (by positivity)
    _ = _ := by ring

theorem second_limit_constant_small (M θ : ℝ) (hM : 1 ≤ M)
    (hsmall : θ < 1 / (512 * M ^ 2)) : 2 * M ^ 2 * θ < 1 / 256 := by
  have hM0 : 0 < M := by linarith
  have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 512 * M ^ 2)).mp hsmall
  nlinarith

theorem separate_bounds (M θ : ℝ) {g s t : ℝ} (hg : 1 < g)
    (hM : 0 < M) (hθ : 0 ≤ θ) (hs : 1 ≤ s) (hsM : s ≤ M * sqrt g)
    (ht : 1 ≤ t) (htg : t ≤ g ^ θ) :
    s * (4 * t * log g + 3 * t * log 4) / (g * log (64 * s)) ≤
        M * sqrt g * g ^ θ * (4 * log g + 3 * log 4) / (g * log 64) ∧
    s ^ 2 * log (2 * t) / (g * log (64 * s)) ≤
        M ^ 2 * (θ * log g + log 2) / log (64 * M * sqrt g) := by
  have hg0 : 0 < g := by linarith
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hS : 1 ≤ M * sqrt g := hs.trans hsM
  have hL0 : 0 < log (64 : ℝ) := by linarith [log_sixtyfour_lower]
  have hlog : 0 ≤ log g := (log_pos hg).le
  have hK : 0 ≤ 4 * log g + 3 * log 4 := by positivity
  have hmono := critical_square_log_monotone hs hS hsM
  have htlog : log (2 * t) ≤ θ * log g + log 2 := by
    rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) ht0.ne']
    have h := log_le_log ht0 htg
    rw [log_rpow hg0 θ] at h
    linarith
  have hden : log (64 : ℝ) ≤ log (64 * s) :=
    log_le_log (by norm_num) (by nlinarith)
  constructor
  · calc
      _ = s * t * (4 * log g + 3 * log 4) / (g * log (64 * s)) := by ring
      _ ≤ s * t * (4 * log g + 3 * log 4) / (g * log 64) :=
        div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hs0.le ht0.le) hK)
          (mul_pos hg0 hL0) (mul_le_mul_of_nonneg_left hden hg0.le)
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul hsM htg ht0.le (by positivity)) hK)
          (mul_nonneg hg0.le hL0.le)
  · calc
      _ = (s ^ 2 / log (64 * s)) * log (2 * t) / g := by ring
      _ ≤ ((M * sqrt g) ^ 2 / log (64 * (M * sqrt g))) *
          (θ * log g + log 2) / g := by
        apply div_le_div_of_nonneg_right _ hg0.le
        exact mul_le_mul hmono htlog (log_nonneg (by linarith : (1 : ℝ) ≤ 2 * t))
          (div_nonneg (sq_nonneg _) (critical_log_pos hS).le)
      _ = _ := by
        rw [mul_pow, sq_sqrt hg0.le]
        simp only [mul_assoc]
        field_simp [hg0.ne']

theorem critical_deep_check_full_proved
    (M θ : ℝ) (hM : 1 ≤ M) (hθ : 0 < θ)
    (hquarter : θ < 1 / 4) (hsmall : θ < 1 / (512 * M ^ 2)) :
    Tendsto
      (fun g : ℝ => M * sqrt g * g ^ θ * (4 * log g + 3 * log 4) / (g * log 64))
      atTop (𝓝 0) ∧
    Tendsto
      (fun g : ℝ => M ^ 2 * (θ * log g + log 2) / log (64 * M * sqrt g))
      atTop (𝓝 (2 * M ^ 2 * θ)) ∧
    ∀ᶠ g : ℝ in atTop, ∀ s t : ℝ,
      1 ≤ s → s ≤ M * sqrt g → 1 ≤ t → t ≤ g ^ θ →
      s * WP.V5.Spectral.criticalDeepExponent g s t / (g * log (64 * s)) =
        s * (4 * t * log g + 3 * t * log 4) / (g * log (64 * s)) +
          s ^ 2 * log (2 * t) / (g * log (64 * s)) ∧
      s * (4 * t * log g + 3 * t * log 4) / (g * log (64 * s)) ≤
        M * sqrt g * g ^ θ * (4 * log g + 3 * log 4) / (g * log 64) ∧
      s ^ 2 * log (2 * t) / (g * log (64 * s)) ≤
        M ^ 2 * (θ * log g + log 2) / log (64 * M * sqrt g) ∧
      s * WP.V5.Spectral.criticalDeepExponent g s t / (g * log (64 * s)) < 1 / 128 := by
  have hM0 : 0 < M := by linarith
  refine ⟨first_limit M θ (by linarith), second_limit M θ hM, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    critical_deep_absorption M θ hM0 hθ hquarter hsmall] with g hg habs
  intro s t hs hsM ht htg
  have hbounds := separate_bounds M θ hg hM0 hθ.le hs hsM ht htg
  refine ⟨?_, hbounds.1, hbounds.2, ?_⟩
  · unfold criticalDeepExponent
    ring
  · have hg0 : 0 < g := by linarith
    have hs0 : 0 < s := by linarith
    apply (div_lt_iff₀ (mul_pos hg0 (critical_log_pos hs))).mpr
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 128 * s)).mp
      (habs s t hs hsM ht htg)
    nlinarith

end WP.V5.CriticalDeepCheck
