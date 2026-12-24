import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The new critical-envelope absorption step in v5 Appendix H,
equation rev:eq-critical-deep-check. No spectral conclusion is assumed. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral
open Real Set Filter
open scoped Topology

lemma log_sixtyfour_lower : (1 / 2 : ℝ) < log 64 := by
  have h := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 64)
  norm_num at h
  linarith

lemma critical_log_pos {x : ℝ} (hx : 1 ≤ x) : 0 < log (64 * x) := by
  have hm := log_le_log (by norm_num : (0 : ℝ) < 64)
    (show (64 : ℝ) ≤ 64 * x by linarith)
  linarith [log_sixtyfour_lower]

lemma critical_square_log_monotone : MonotoneOn (fun x : ℝ => x ^ 2 / log (64 * x)) (Ici 1) := by
  intro x hx y hy hxy
  change 1 ≤ x at hx
  change 1 ≤ y at hy
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  let u := y / x
  have hu : 1 ≤ u := (le_div_iff₀ hx0).mpr (by simpa using hxy)
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hL : (1 / 2 : ℝ) ≤ log (64 * x) := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 64)
      (show (64 : ℝ) ≤ 64 * x by linarith)
    linarith [log_sixtyfour_lower]
  have hlog : log (64 * y) = log (64 * x) + log u := by
    rw [← log_mul (by positivity : (64 : ℝ) * x ≠ 0) hu0.ne']
    congr 1
    dsimp [u]
    field_simp
  have hsmall := log_le_sub_one_of_pos hu0
  have hsq : 0 ≤ u ^ 2 - 1 := by nlinarith
  have hmul := mul_nonneg hsq (sub_nonneg.mpr hL)
  have hbound : log u ≤ (u ^ 2 - 1) * log (64 * x) := by
    nlinarith [sq_nonneg (u - 1)]
  apply (div_le_div_iff₀ (critical_log_pos hx) (critical_log_pos hy)).mpr
  have he : x * u = y := by dsimp [u]; field_simp
  rw [hlog]
  calc
    _ ≤ x ^ 2 * (log (64 * x) + (u ^ 2 - 1) * log (64 * x)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hbound) (sq_nonneg x)
    _ = (x * u) ^ 2 * log (64 * x) := by ring
    _ = _ := by rw [he]

def criticalDeepExponent (g s t : ℝ) : ℝ :=
  4 * t * log g + s * log (2 * t) + 3 * t * log 4

def criticalFirstEnvelope (M θ g : ℝ) : ℝ :=
  M * (4 * log g + 3 * log 4) / (g ^ (1 / 2 - θ) * log 64)

def criticalSecondEnvelope (M θ g : ℝ) : ℝ :=
  M ^ 2 * ((θ + log 2 / log g) / (log (64 * M) / log g + 1 / 2))

lemma criticalFirstEnvelope_tendsto (M θ : ℝ) (hθ : θ < 1 / 2) :
    Tendsto (criticalFirstEnvelope M θ) atTop (𝓝 0) := by
  have hδ : 0 < (1 / 2 : ℝ) - θ := by linarith
  have hl := (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero
  have hi := tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hδ)
  have h := ((hl.const_mul 4).add (hi.const_mul (3 * log 4))).const_mul (M / log 64)
  convert h using 1
  · funext g
    dsimp [criticalFirstEnvelope]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · norm_num

lemma criticalSecondEnvelope_tendsto (M θ : ℝ) :
    Tendsto (criticalSecondEnvelope M θ) atTop (𝓝 (2 * M ^ 2 * θ)) := by
  have hi : Tendsto (fun g : ℝ => (log g)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_log_atTop
  have hn := (tendsto_const_nhds : Tendsto (fun _g : ℝ => θ) atTop (𝓝 θ)).add
    (hi.const_mul (log 2))
  have hd := (hi.const_mul (log (64 * M))).add_const (1 / 2)
  have hh := hn.div hd (by norm_num : log (64 * M) * 0 + 1 / 2 ≠ (0 : ℝ))
  have h := hh.const_mul (M ^ 2)
  convert h using 1
  · funext g
    dsimp [criticalSecondEnvelope]
    simp only [div_eq_mul_inv]
  · ring

lemma criticalFirstEnvelope_eq (M θ : ℝ) {g : ℝ} (hg : 0 < g) :
    criticalFirstEnvelope M θ g =
      M * sqrt g * g ^ θ * (4 * log g + 3 * log 4) / (g * log 64) := by
  rw [criticalFirstEnvelope, rpow_sub hg, ← sqrt_eq_rpow]
  have hs : sqrt g ≠ 0 := (sqrt_pos.mpr hg).ne'
  have hp : g ^ θ ≠ 0 := (rpow_pos_of_pos hg θ).ne'
  have hL : log (64 : ℝ) ≠ 0 :=
    (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) log_sixtyfour_lower).ne'
  field_simp [hs, hp, hg.ne', hL]
  rw [sq_sqrt hg.le]

lemma criticalSecondEnvelope_eq (M θ : ℝ) {g : ℝ} (hg : 1 < g) (hM : 0 < M)
    (hS : 1 ≤ M * sqrt g) :
    criticalSecondEnvelope M θ g =
      M ^ 2 * (θ * log g + log 2) / log (64 * (M * sqrt g)) := by
  have hl : 0 < log g := log_pos hg
  have hL : 0 < log (64 * (M * sqrt g)) := critical_log_pos hS
  have he : log (64 * (M * sqrt g)) = log (64 * M) + log g / 2 := by
    rw [show 64 * (M * sqrt g) = (64 * M) * sqrt g by ring,
      log_mul (by positivity : (64 : ℝ) * M ≠ 0) (by positivity : sqrt g ≠ 0),
      log_sqrt (by linarith : 0 ≤ g)]
  unfold criticalSecondEnvelope
  rw [he] at hL ⊢
  have hd : log (64 * M) / log g + 1 / 2 ≠ 0 := by
    apply ne_of_gt
    apply (div_pos hL hl).trans_eq
    field_simp [hl.ne']
  field_simp [hl.ne', hd, hL.ne']

lemma critical_uniform_ratio_bound (M θ : ℝ) {g s t : ℝ} (hg : 1 < g) (hM : 0 < M)
    (hθ : 0 ≤ θ) (hs : 1 ≤ s) (hsM : s ≤ M * sqrt g)
    (ht : 1 ≤ t) (htg : t ≤ g ^ θ) :
    s * criticalDeepExponent g s t / (g * log (64 * s)) ≤
      criticalFirstEnvelope M θ g + criticalSecondEnvelope M θ g := by
  have hg0 : 0 < g := by linarith
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hS : 1 ≤ M * sqrt g := hs.trans hsM
  have hLs := critical_log_pos hs
  have hL0 : 0 < log (64 : ℝ) := by linarith [log_sixtyfour_lower]
  have hlog : 0 ≤ log g := (log_pos hg).le
  have hK : 0 ≤ 4 * log g + 3 * log 4 := by positivity
  have hmono := critical_square_log_monotone hs hS hsM
  have htlog : log (2 * t) ≤ θ * log g + log 2 := by
    rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) ht0.ne']
    have h := log_le_log ht0 htg
    rw [log_rpow hg0 θ] at h
    linarith
  have hnum : 0 ≤ θ * log g + log 2 := by positivity
  have hden : log (64 : ℝ) ≤ log (64 * s) :=
    log_le_log (by norm_num) (by nlinarith)
  have hA : s * t * (4 * log g + 3 * log 4) / (g * log (64 * s)) ≤
      criticalFirstEnvelope M θ g := by
    rw [criticalFirstEnvelope_eq M θ hg0]
    calc
      _ ≤ s * t * (4 * log g + 3 * log 4) / (g * log 64) :=
        div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hs0.le ht0.le) hK)
          (mul_pos hg0 hL0) (mul_le_mul_of_nonneg_left hden hg0.le)
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul hsM htg ht0.le (by positivity)) hK)
          (mul_nonneg hg0.le hL0.le)
  have hB : s ^ 2 * log (2 * t) / (g * log (64 * s)) ≤
      criticalSecondEnvelope M θ g := by
    rw [criticalSecondEnvelope_eq M θ hg hM hS]
    calc
      _ = (s ^ 2 / log (64 * s)) * log (2 * t) / g := by ring
      _ ≤ ((M * sqrt g) ^ 2 / log (64 * (M * sqrt g))) *
          (θ * log g + log 2) / g := by
        apply div_le_div_of_nonneg_right _ hg0.le
        exact mul_le_mul hmono htlog (log_nonneg (by linarith : (1 : ℝ) ≤ 2 * t))
          (div_nonneg (sq_nonneg _) (critical_log_pos hS).le)
      _ = _ := by
        rw [mul_pow, sq_sqrt hg0.le]
        field_simp [hg0.ne']
  have he : s * criticalDeepExponent g s t / (g * log (64 * s)) =
      s * t * (4 * log g + 3 * log 4) / (g * log (64 * s)) +
        s ^ 2 * log (2 * t) / (g * log (64 * s)) := by
    unfold criticalDeepExponent
    ring
  rw [he]
  exact add_le_add hA hB

/-- The v5 replacement of Huang's quadratic-genus absorption hypothesis.
The single eventual threshold works for all carrier complexities s and orders t in the envelope. -/
theorem critical_deep_absorption (M θ : ℝ) (hM : 0 < M) (hθ : 0 < θ)
    (hquarter : θ < 1 / 4) (hsmall : θ < 1 / (512 * M ^ 2)) :
    ∀ᶠ g : ℝ in atTop, ∀ s t : ℝ, 1 ≤ s → s ≤ M * sqrt g →
      1 ≤ t → t ≤ g ^ θ →
      criticalDeepExponent g s t < g * log (64 * s) / (128 * s) := by
  have hlim := (criticalFirstEnvelope_tendsto M θ (by linarith)).add
    (criticalSecondEnvelope_tendsto M θ)
  have hlim' : Tendsto (fun g => criticalFirstEnvelope M θ g + criticalSecondEnvelope M θ g)
      atTop (𝓝 (2 * M ^ 2 * θ)) := by simpa only [zero_add] using hlim
  have hconst : 2 * M ^ 2 * θ < (1 / 128 : ℝ) := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 512 * M ^ 2)).mp hsmall
    nlinarith
  filter_upwards [eventually_gt_atTop (1 : ℝ), hlim'.eventually (gt_mem_nhds hconst)]
    with g hg hbound
  intro s t hs hsM ht htg
  have hr := (critical_uniform_ratio_bound M θ hg hM hθ.le hs hsM ht htg).trans_lt hbound
  have hgp : 0 < g := by linarith
  have hsp : 0 < s := by linarith
  have hLp := critical_log_pos hs
  have hr' := (div_lt_iff₀ (mul_pos hgp hLp)).mp hr
  apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 128 * s)).mpr
  nlinarith

theorem critical_deep_absorption_nat (M θ : ℝ) (hM : 0 < M) (hθ : 0 < θ)
    (hquarter : θ < 1 / 4) (hsmall : θ < 1 / (512 * M ^ 2)) :
    ∀ᶠ g : ℕ in atTop, ∀ n t : ℕ, 1 ≤ t → (n + 1 : ℝ) ≤ M * sqrt g →
      (t : ℝ) ≤ (g : ℝ) ^ θ →
      criticalDeepExponent g (n + 1) t <
        (g : ℝ) * log (64 * (n + 1 : ℝ)) / (128 * (n + 1 : ℝ)) := by
  have h := (tendsto_natCast_atTop_atTop :
    Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop).eventually
      (critical_deep_absorption M θ hM hθ hquarter hsmall)
  filter_upwards [h] with g hg
  intro n t ht hn htg
  exact hg (n + 1) t (by have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
    hn (by exact_mod_cast ht) htg

theorem critical_deep_exponential_suppression (M θ : ℝ) (hM : 0 < M) (hθ : 0 < θ)
    (hquarter : θ < 1 / 4) (hsmall : θ < 1 / (512 * M ^ 2)) :
    ∀ᶠ g : ℝ in atTop, ∀ s t N : ℝ, 1 ≤ s → s ≤ M * sqrt g →
      1 ≤ t → t ≤ g ^ θ → g ≤ N →
      exp (criticalDeepExponent g s t - N * log (64 * s) / (128 * s)) < 1 := by
  filter_upwards [critical_deep_absorption M θ hM hθ hquarter hsmall] with g hg
  intro s t N hs hsM ht htg hN
  apply exp_lt_one_iff.mpr
  have hb := hg s t hs hsM ht htg
  have hmono : g * log (64 * s) / (128 * s) ≤ N * log (64 * s) / (128 * s) := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hN (critical_log_pos hs).le) (by positivity)
  linarith

end WP.V5.Spectral
