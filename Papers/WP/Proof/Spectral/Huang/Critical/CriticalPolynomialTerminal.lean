import Papers.WP.Proof.Spectral.Huang.Critical.CriticalRecordDomain

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral
open Real Filter
open scoped Topology

/-- The genuinely new growing-degree terminal absorption. It is uniform over
all degrees in the critical power envelope and over all actual cusp budgets;
no trace estimate is assumed here. -/
theorem critical_polynomial_terminal (M σ : ℝ) (D : ℕ) (_hM : 0 < M) (hσ : 0 < σ)
    (hsmall : 4 * σ * D < 1 / 2) :
    ∀ᶠ g : ℝ in atTop, ∀ Q : ℕ, 2 ≤ Q → (Q : ℝ) ≤ g ^ σ →
      ∀ s : ℝ, 0 ≤ s → s ≤ M * sqrt g →
      (7 : ℝ) ^ Q * ((D * (Q + 2) : ℕ) : ℝ) ^ (D * (Q + 2)) * (s / g) ^ Q ≤
        (1 / 2 : ℝ) ^ Q := by
  have hneg : 4 * σ * D - 1 / 2 < 0 := by linarith
  have hlim : Tendsto (fun g : ℝ => 7 * M * g ^ (4 * σ * D - 1 / 2)) atTop (𝓝 0) := by
    have hp : 0 < (1 / 2 : ℝ) - 4 * σ * D := by linarith
    have he : 4 * σ * D - 1 / 2 = -((1 / 2 : ℝ) - 4 * σ * D) := by ring
    simp_rw [he]
    convert (tendsto_rpow_neg_atTop hp).const_mul (7 * M) using 1
    simp
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hσ).eventually (eventually_ge_atTop (2 * (D : ℝ))),
    hlim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with g hg hlarge hhalf
  intro Q hQ hQg s hs hsM
  have hg0 : 0 < g := by linarith
  have hq : (Q + 2 : ℝ) ≤ 2 * Q := by exact_mod_cast (show Q + 2 ≤ 2 * Q by omega)
  have he : D * (Q + 2) ≤ (2 * D) * Q := by nlinarith
  have hp : (1 : ℝ) ≤ g ^ (2 * σ) := one_le_rpow hg (by positivity)
  have hb : ((D * (Q + 2) : ℕ) : ℝ) ≤ g ^ (2 * σ) := by
    calc
      _ ≤ 2 * (D : ℝ) * Q := by exact_mod_cast he
      _ ≤ 2 * (D : ℝ) * g ^ σ := mul_le_mul_of_nonneg_left hQg (by positivity)
      _ ≤ g ^ σ * g ^ σ := mul_le_mul_of_nonneg_right hlarge (by positivity)
      _ = _ := by rw [← rpow_add hg0]; congr 1; ring
  have hpower : ((D * (Q + 2) : ℕ) : ℝ) ^ (D * (Q + 2)) ≤
      (g ^ (4 * σ * D)) ^ Q := by
    calc
      _ ≤ (g ^ (2 * σ)) ^ (D * (Q + 2)) := by gcongr
      _ ≤ (g ^ (2 * σ)) ^ ((2 * D) * Q) := pow_le_pow_right₀ hp he
      _ = _ := by
        have hi : (g ^ (2 * σ)) ^ (2 * D) = g ^ (4 * σ * D) := by
          rw [← rpow_mul_natCast hg0.le]
          congr 1
          push_cast
          ring
        rw [pow_mul, hi]
  have hsdiv : s / g ≤ M * g ^ (-(1 / 2 : ℝ)) := by
    apply (div_le_iff₀ hg0).mpr
    have heq : g ^ (-(1 / 2 : ℝ)) * g = sqrt g := by
      have hh : g ^ (-(1 / 2 : ℝ)) * g ^ (1 : ℝ) = g ^ (1 / 2 : ℝ) := by
        rw [← rpow_add hg0]
        norm_num
      simpa only [rpow_one, sqrt_eq_rpow] using hh
    calc
      s ≤ M * sqrt g := hsM
      _ = M * (g ^ (-(1 / 2 : ℝ)) * g) := congrArg (fun z => M * z) heq.symm
      _ = _ := by ring
  have hbase : 7 * g ^ (4 * σ * D) * (s / g) ≤ (1 / 2 : ℝ) := by
    calc
      _ ≤ 7 * g ^ (4 * σ * D) * (M * g ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = 7 * M * g ^ (4 * σ * D - 1 / 2) := by
        rw [sub_eq_add_neg, rpow_add hg0]
        ring
      _ ≤ _ := hhalf.le
  calc
    _ ≤ 7 ^ Q * (g ^ (4 * σ * D)) ^ Q * (s / g) ^ Q := by gcongr
    _ = (7 * g ^ (4 * σ * D) * (s / g)) ^ Q := by rw [mul_pow, mul_pow]
    _ ≤ _ := by gcongr

end WP.V5.Spectral
