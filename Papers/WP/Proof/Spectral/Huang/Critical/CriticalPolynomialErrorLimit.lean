import Papers.WP.Proof.Spectral.Huang.Critical.CriticalPolynomialTrace

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral
open Real Filter
open scoped _root_.Topology

def criticalPolynomialError (C₀ D₀ g n Q : ℕ) : ℝ :=
  2 * (n + 1 : ℝ) ^ 3 * ((((3 * C₀ * Q : ℕ) : ℝ) ^ D₀) ^ 3) / (g : ℝ) ^ 2 +
    (n + 1 : ℝ) ^ 2 / (g : ℝ) * (1 / 2 : ℝ) ^ Q

lemma critical_polynomial_error_bound (M σ : ℝ) (C₀ D₀ g n Q : ℕ)
    (hM : 0 < M) (hg : 0 < g) (hn : (n + 1 : ℝ) ≤ M * sqrt g)
    (hQ : (Q : ℝ) ≤ (g : ℝ) ^ σ) :
    criticalPolynomialError C₀ D₀ g n Q ≤
      (2 * M ^ 3 * (3 * C₀ : ℝ) ^ (3 * D₀)) * (g : ℝ) ^ (3 * σ * D₀ - 1 / 2) +
        M ^ 2 * (1 / 2 : ℝ) ^ Q := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hs3 : (n + 1 : ℝ) ^ 3 ≤ M ^ 3 * (sqrt g) ^ 3 := by
    calc
      _ ≤ (M * sqrt g) ^ 3 := by gcongr
      _ = _ := mul_pow _ _ _
  have hqpow : (Q : ℝ) ^ (3 * D₀) ≤ (g : ℝ) ^ (3 * σ * D₀) := by
    calc
      _ ≤ ((g : ℝ) ^ σ) ^ (3 * D₀) := by gcongr
      _ = _ := by rw [← rpow_mul_natCast hg0.le]; congr 1; push_cast; ring
  have hcoeff : ((((3 * C₀ * Q : ℕ) : ℝ) ^ D₀) ^ 3) ≤
      (3 * C₀ : ℝ) ^ (3 * D₀) * (g : ℝ) ^ (3 * σ * D₀) := by
    calc
      _ = (3 * C₀ : ℝ) ^ (3 * D₀) * (Q : ℝ) ^ (3 * D₀) := by
        push_cast
        rw [← pow_mul, ← mul_pow]
        congr 1
        omega
      _ ≤ _ := mul_le_mul_of_nonneg_left hqpow (by positivity)
  have hr : (sqrt (g : ℝ)) ^ 3 * (g : ℝ) ^ (3 * σ * D₀) / (g : ℝ) ^ 2 =
      (g : ℝ) ^ (3 * σ * D₀ - 1 / 2) := by
    rw [sqrt_eq_rpow, ← rpow_mul_natCast hg0.le, ← rpow_add hg0,
      ← rpow_natCast (g : ℝ) 2, ← rpow_sub hg0]
    congr 1
    norm_num
    ring
  have hfirst : 2 * (n + 1 : ℝ) ^ 3 * ((((3 * C₀ * Q : ℕ) : ℝ) ^ D₀) ^ 3) /
      (g : ℝ) ^ 2 ≤ (2 * M ^ 3 * (3 * C₀ : ℝ) ^ (3 * D₀)) *
        (g : ℝ) ^ (3 * σ * D₀ - 1 / 2) := by
    calc
      _ ≤ 2 * (M ^ 3 * (sqrt g) ^ 3) *
          ((3 * C₀ : ℝ) ^ (3 * D₀) * (g : ℝ) ^ (3 * σ * D₀)) / (g : ℝ) ^ 2 := by gcongr
      _ = (2 * M ^ 3 * (3 * C₀ : ℝ) ^ (3 * D₀)) *
          ((sqrt g) ^ 3 * (g : ℝ) ^ (3 * σ * D₀) / (g : ℝ) ^ 2) := by ring
      _ = _ := by rw [hr]
  have hs2 : (n + 1 : ℝ) ^ 2 ≤ M ^ 2 * g := by
    have hh : (n + 1 : ℝ) ^ 2 ≤ (M * sqrt g) ^ 2 := by gcongr
    nlinarith [sq_sqrt hg0.le]
  have hsecond : (n + 1 : ℝ) ^ 2 / (g : ℝ) * (1 / 2 : ℝ) ^ Q ≤
      M ^ 2 * (1 / 2 : ℝ) ^ Q := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (div_le_iff₀ hg0).mpr hs2
  exact add_le_add hfirst hsecond

/-- The full coefficient multiplying N_* is genuinely o(1), for every growing
degree sequence in the proved envelope. This also handles logarithmic degrees. -/
theorem critical_polynomial_error_tendsto (M σ : ℝ) (C₀ D₀ : ℕ)
    (hM : 0 < M) (hsmall : 3 * σ * D₀ < 1 / 2) (n Q : ℕ → ℕ)
    (hn : ∀ᶠ g : ℕ in atTop, (n g + 1 : ℝ) ≤ M * sqrt g)
    (hQ : ∀ᶠ g : ℕ in atTop, (Q g : ℝ) ≤ (g : ℝ) ^ σ)
    (hQgrows : Tendsto Q atTop atTop) :
    Tendsto (fun g : ℕ => criticalPolynomialError C₀ D₀ g (n g) (Q g)) atTop (𝓝 0) := by
  have hp : 0 < (1 / 2 : ℝ) - 3 * σ * D₀ := by linarith
  have hpower : Tendsto (fun g : ℕ => (g : ℝ) ^ (3 * σ * D₀ - 1 / 2)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop hp).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop)
    convert hh using 1
    funext g
    congr 1
    ring
  have hhalf : Tendsto (fun g : ℕ => (1 / 2 : ℝ) ^ Q g) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp hQgrows
  have hupper := (hpower.const_mul (2 * M ^ 3 * (3 * C₀ : ℝ) ^ (3 * D₀))).add
    (hhalf.const_mul (M ^ 2))
  simp only [mul_zero, add_zero] at hupper
  apply squeeze_zero' (Filter.Eventually.of_forall (fun g => by
    unfold criticalPolynomialError
    positivity)) _ hupper
  filter_upwards [hn, hQ, eventually_ge_atTop 1] with g hng hQG hg
  exact critical_polynomial_error_bound M σ C₀ D₀ g (n g) (Q g) hM (by omega) hng hQG

end WP.V5.Spectral
