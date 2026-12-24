import Papers.WP.Proof.Spectral.Huang.Critical.CriticalPolynomialTerminal

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral
open Real Filter
open scoped Topology

/-- Every fixed power in the monomial and coefficient thresholds is dominated
by the genus-to-cusp ratio at sufficiently small degree exponent. -/
theorem sublinear_polynomial_power_budget (A σ : ℝ) (C : ℕ) (hA : 0 ≤ A) (hσ : 0 < σ)
    (hsmall : 2 * σ * C ≤ 1) :
    ∀ᶠ τ : ℝ in atTop, ∀ Q : ℕ, 2 ≤ Q → (Q : ℝ) ≤ τ ^ σ →
      (A * (Q + 2 : ℝ)) ^ C ≤ τ := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hσ).eventually (eventually_ge_atTop (2 * A))] with τ hτ hlarge
  intro Q hQ hdeg
  have hQ₂ : (Q + 2 : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast (show Q + 2 ≤ 2 * Q by omega)
  have hbase : A * (Q + 2 : ℝ) ≤ τ ^ (2 * σ) := calc
    _ ≤ A * (2 * (Q : ℝ)) := mul_le_mul_of_nonneg_left hQ₂ hA
    _ = 2 * A * Q := by ring
    _ ≤ (2 * A) * τ ^ σ := mul_le_mul_of_nonneg_left hdeg (by positivity)
    _ ≤ τ ^ σ * τ ^ σ := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = _ := by rw [← rpow_add (by linarith : 0 < τ)]; congr 1; ring
  calc
    _ ≤ (τ ^ (2 * σ)) ^ C := pow_le_pow_left₀ (by positivity) hbase _
    _ = τ ^ (2 * σ * C) := (rpow_mul_natCast (by positivity) _ _).symm
    _ ≤ τ ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hτ hsmall
    _ = _ := rpow_one τ

/-- Terminal error absorption at sublinear density depends on `τ` alone. -/
theorem sublinear_polynomial_terminal (σ : ℝ) (D : ℕ) (hσ : 0 < σ)
    (hsmall : 4 * σ * D < 1) :
    ∀ᶠ τ : ℝ in atTop, ∀ Q : ℕ, 2 ≤ Q → (Q : ℝ) ≤ τ ^ σ →
      (7 : ℝ) ^ Q * ((D * (Q + 2) : ℕ) : ℝ) ^ (D * (Q + 2)) * (1 / τ) ^ Q ≤
        (1 / 2 : ℝ) ^ Q := by
  have hsq : Tendsto (fun τ : ℝ => τ ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have hterm := hsq.eventually (critical_polynomial_terminal 1 (σ / 2) D
    zero_lt_one (by positivity) (by linarith))
  filter_upwards [hterm, eventually_ge_atTop (1 : ℝ)] with τ hτ ht
  intro Q hQ hdeg
  have ht' : 0 < τ := by linarith
  have he : (τ ^ (2 : ℕ)) ^ (σ / 2) = τ ^ σ := by
    rw [← rpow_natCast τ 2, ← rpow_mul ht'.le]
    congr 1
    push_cast
    ring
  have hτ' : τ ≤ 1 * sqrt (τ ^ 2) := by rw [one_mul, sqrt_sq ht'.le]
  have hratio : τ / τ ^ 2 = 1 / τ := by field_simp [ht'.ne']
  simpa only [hratio] using hτ Q hQ (hdeg.trans_eq he.symm) τ ht'.le hτ'

/-- The power degree in Proposition S.8 is admissible on the same ratio domain. -/
theorem sublinear_power_degree_envelope (σ : ℝ) (hσ : 0 < σ) :
    ∀ᶠ τ : ℝ in atTop, 2 ≤ ⌊τ ^ σ⌋₊ ∧ (⌊τ ^ σ⌋₊ : ℝ) ≤ τ ^ σ := by
  filter_upwards [(tendsto_rpow_atTop hσ).eventually (eventually_ge_atTop (2 : ℝ))] with τ hτ
  exact ⟨Nat.le_floor (by exact_mod_cast hτ), Nat.floor_le (by linarith)⟩

/-- The logarithmic degree choice in Proposition S.8 lies in any positive
power envelope of the same genus-to-cusp ratio. -/
theorem sublinear_log_degree_envelope (K σ : ℝ) (hK : 0 < K) (hσ : 0 < σ) :
    ∀ᶠ τ : ℝ in atTop, 2 ≤ ⌈K * log τ⌉₊ ∧ (⌈K * log τ⌉₊ : ℝ) ≤ τ ^ σ := by
  have hsmall := (isLittleO_log_rpow_atTop hσ).bound
    (show 0 < 1 / (2 * K) by positivity)
  have hbig := (tendsto_log_atTop.eventually (eventually_gt_atTop (1 / K)))
  filter_upwards [hsmall, hbig, eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hσ).eventually (eventually_ge_atTop (2 : ℝ))] with τ hl hL hτ hpow
  have hlog : 0 ≤ log τ := log_nonneg hτ
  have hmul : 1 < K * log τ := by
    have := (div_lt_iff₀ hK).mp hL
    linarith
  have hceil := Nat.le_ceil (K * log τ)
  have h2 : 2 ≤ ⌈K * log τ⌉₊ := by
    have hh : (1 : ℝ) < (⌈K * log τ⌉₊ : ℝ) := hmul.trans_le hceil
    exact_mod_cast hh
  refine ⟨h2, ?_⟩
  have hhalf : K * log τ ≤ τ ^ σ / 2 := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog, abs_of_nonneg (by positivity)] at hl
    have hh := (le_div_iff₀ (show (0 : ℝ) < 2 * K by positivity)).mp (by
      simpa only [one_div, inv_mul_eq_div] using hl)
    linarith
  have hup := Nat.ceil_lt_add_one (show 0 ≤ K * log τ by positivity)
  linarith

/-- The error in (S.14) divided by `D = (n+1)^2/g` vanishes for every
cofinal degree choice in the power envelope, as used in Appendix V.1. -/
theorem sublinear_polynomial_relative_error_tendsto {ι : Type*} {l : Filter ι}
    (τ : ι → ℝ) (Q : ι → ℕ) (C₀ D₀ : ℕ) (σ : ℝ)
    (hsmall : 3 * σ * D₀ < 1) (hτ : Tendsto τ l atTop) (hQ : Tendsto Q l atTop)
    (hdeg : ∀ᶠ i in l, (Q i : ℝ) ≤ τ i ^ σ) :
    Tendsto (fun i => 2 * ((((3 * C₀ * Q i : ℕ) : ℝ) ^ D₀) ^ 3) / τ i +
      (1 / 2 : ℝ) ^ Q i) l (𝓝 0) := by
  have hpower : Tendsto (fun i => (τ i) ^ (3 * σ * D₀ - 1)) l (𝓝 0) := by
    rw [show 3 * σ * D₀ - 1 = -(1 - 3 * σ * D₀) by ring]
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - 3 * σ * D₀)).comp hτ
  have hhalf : Tendsto (fun i => (1 / 2 : ℝ) ^ Q i) l (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 : ℝ) / 2 < 1)).comp hQ
  have hupper := (hpower.const_mul (2 * (3 * C₀ : ℝ) ^ (3 * D₀))).add hhalf
  simp only [mul_zero, zero_add] at hupper
  apply squeeze_zero' _ _ hupper
  · filter_upwards [hτ.eventually (eventually_ge_atTop (1 : ℝ))] with i h
    have : 0 ≤ τ i := by linarith
    positivity
  · filter_upwards [hτ.eventually (eventually_ge_atTop (1 : ℝ)), hdeg] with i ht hQi
    have ht0 : 0 < τ i := by linarith
    have hqpow : (Q i : ℝ) ^ (3 * D₀) ≤ τ i ^ (3 * σ * D₀) := by
      calc
        _ ≤ (τ i ^ σ) ^ (3 * D₀) := by gcongr
        _ = _ := by rw [← rpow_mul_natCast ht0.le]; congr 1; push_cast; ring
    have hcoeff : ((((3 * C₀ * Q i : ℕ) : ℝ) ^ D₀) ^ 3) ≤
        (3 * C₀ : ℝ) ^ (3 * D₀) * τ i ^ (3 * σ * D₀) := by
      calc
        _ = (3 * C₀ : ℝ) ^ (3 * D₀) * (Q i : ℝ) ^ (3 * D₀) := by
          push_cast
          rw [← pow_mul, ← mul_pow]
          congr 1
          omega
        _ ≤ _ := mul_le_mul_of_nonneg_left hqpow (by positivity)
    refine add_le_add ?_ le_rfl
    calc
      _ ≤ 2 * ((3 * C₀ : ℝ) ^ (3 * D₀) * τ i ^ (3 * σ * D₀)) / τ i := by gcongr
      _ = (2 * (3 * C₀ : ℝ) ^ (3 * D₀)) * (τ i ^ (3 * σ * D₀) / τ i) := by ring
      _ = _ := by nth_rw 2 [← rpow_one (τ i)]; rw [← rpow_sub ht0]

end WP.V5.Spectral
