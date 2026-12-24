import Papers.WP.Proof.Spectral.Huang.Critical.CriticalPolynomialErrorLimit
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalTailDomain

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral
open Real Filter
open scoped _root_.Topology

def huangLogDegree (K : ℝ) (g : ℕ) : ℕ := ⌈K * log (g : ℝ)⌉₊

lemma huangLogDegree_tendsto (K : ℝ) (hK : 0 < K) : Tendsto (huangLogDegree K) atTop atTop := by
  have hl := (Filter.Tendsto.const_mul_atTop hK (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop)))
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [hl.eventually (eventually_ge_atTop (N : ℝ))] with g hg
  have hh := hg.trans (Nat.le_ceil (K * log (g : ℝ)))
  exact_mod_cast hh

lemma huangLogDegree_le_rpow (K σ : ℝ) (hK : 0 < K) (hσ : 0 < σ) :
    ∀ᶠ g : ℕ in atTop, (huangLogDegree K g : ℝ) ≤ (g : ℝ) ^ σ := by
  have hlog := (isLittleO_log_rpow_atTop hσ).tendsto_div_nhds_zero
  have hinv := tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hσ)
  have hlim : Tendsto (fun x : ℝ => (K * log x + 1) / x ^ σ) atTop (𝓝 0) := by
    convert (hlog.const_mul K).add hinv using 1
    · funext x
      simp only [div_eq_mul_inv, Function.comp_apply]
      ring
    · simp
  have hnat := (tendsto_natCast_atTop_atTop :
    Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop).eventually
    (hlim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)))
  filter_upwards [hnat, eventually_ge_atTop 1] with g hg hg1
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hlog0 : 0 ≤ log (g : ℝ) := log_nonneg (by exact_mod_cast hg1)
  have hc := (Nat.ceil_lt_add_one (mul_nonneg hK.le hlog0)).le
  exact hc.trans (le_of_lt ((div_lt_one (rpow_pos_of_pos hg0 σ)).mp hg))

/-- A uniform relative bound, stronger than mere absolute o(1), needed for
the expected-count rate even when (n+1)²/g tends to zero. -/
lemma critical_polynomial_error_relative (M σ : ℝ) (C₀ D₀ : ℕ) (_hM : 0 < M)
    (hsmall : 3 * σ * D₀ < 1 / 2) :
    ∀ᶠ g : ℕ in atTop, ∀ n Q : ℕ,
      (n + 1 : ℝ) ≤ M * sqrt g → (Q : ℝ) ≤ (g : ℝ) ^ σ →
      criticalPolynomialError C₀ D₀ g n Q ≤ 2 * (n + 1 : ℝ) ^ 2 / (g : ℝ) := by
  have hp : 0 < (1 / 2 : ℝ) - 3 * σ * D₀ := by linarith
  have hpower : Tendsto (fun g : ℕ => (g : ℝ) ^ (3 * σ * D₀ - 1 / 2)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop hp).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop)
    convert hh using 1
    funext g
    congr 1
    ring
  have hlim := hpower.const_mul (2 * M * (3 * C₀ : ℝ) ^ (3 * D₀))
  simp only [mul_zero] at hlim
  filter_upwards [hlim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop 1] with g hcoef hg
  intro n Q hn hQ
  let m : ℝ := (n + 1 : ℝ) / sqrt g
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hsqrt : 0 < sqrt (g : ℝ) := sqrt_pos.mpr hg0
  have hm : 0 < m := by dsimp [m]; positivity
  have hmn : (n + 1 : ℝ) ≤ m * sqrt g := by dsimp [m]; rw [div_mul_cancel₀ _ hsqrt.ne']
  have hmM : m ≤ M := (div_le_iff₀ hsqrt).mpr hn
  have hsq : m ^ 2 = (n + 1 : ℝ) ^ 2 / (g : ℝ) := by
    dsimp [m]
    rw [div_pow, sq_sqrt hg0.le]
  have hcube : m ^ 3 = m * ((n + 1 : ℝ) ^ 2 / (g : ℝ)) := by rw [← hsq]; ring
  have hb := critical_polynomial_error_bound m σ C₀ D₀ g n Q hm (by omega) hmn hQ
  rw [hcube, hsq] at hb
  have hb' : criticalPolynomialError C₀ D₀ g n Q ≤ ((n + 1 : ℝ) ^ 2 / (g : ℝ)) *
      (2 * m * (3 * C₀ : ℝ) ^ (3 * D₀) * (g : ℝ) ^ (3 * σ * D₀ - 1 / 2) +
        (1 / 2 : ℝ) ^ Q) := hb.trans_eq (by ring)
  have hcm : 2 * m * (3 * C₀ : ℝ) ^ (3 * D₀) * (g : ℝ) ^ (3 * σ * D₀ - 1 / 2) ≤ 1 := by
    calc
      _ ≤ 2 * M * (3 * C₀ : ℝ) ^ (3 * D₀) * (g : ℝ) ^ (3 * σ * D₀ - 1 / 2) := by gcongr
      _ ≤ _ := hcoef.le
  have hh : (1 / 2 : ℝ) ^ Q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc
    _ ≤ _ := hb'
    _ ≤ ((n + 1 : ℝ) ^ 2 / (g : ℝ)) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end WP.V5.Spectral
