import Papers.WP.Proof.Spectral.Huang.Critical.CriticalRecordDomain

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral
open Real Filter
open scoped Topology

lemma critical_degree_support_domain (L θ σ : ℝ) (hL : 1 ≤ L) (hσθ : σ < θ) :
    ∀ᶠ g : ℕ in atTop, ∀ Q : ℕ, 2 ≤ Q → (Q : ℝ) ≤ (g : ℝ) ^ σ →
      (L + 2) * ((Q + 2 : ℕ) : ℝ) ≤ (g : ℝ) ^ θ := by
  have hd : 0 < θ - σ := by linarith
  have hevent := (tendsto_natCast_atTop_atTop :
    Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop).eventually
    ((tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (2 * (L + 2))))
  filter_upwards [hevent, eventually_ge_atTop 1] with g hlarge hg
  intro Q hQ hQg
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hq : ((Q + 2 : ℕ) : ℝ) ≤ 2 * Q := by exact_mod_cast (show Q + 2 ≤ 2 * Q by omega)
  calc
    _ ≤ (L + 2) * (2 * (Q : ℝ)) := mul_le_mul_of_nonneg_left hq (by linarith)
    _ ≤ (2 * (L + 2)) * (g : ℝ) ^ σ := by nlinarith
    _ ≤ (g : ℝ) ^ (θ - σ) * (g : ℝ) ^ σ :=
      mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = _ := by rw [← rpow_add hg0]; congr 1; ring

lemma critical_canonical_coefficient_ratio (M σ : ℝ) (C₀ D₀ : ℕ)
    (hM : 0 < M) (_hC : 1 ≤ C₀) (hD : 1 ≤ D₀)
    (hsmall : σ * max (3 * C₀) D₀ < 1 / 2) :
    ∀ᶠ g : ℕ in atTop, ∀ n Q : ℕ, 1 ≤ Q →
      (n + 1 : ℝ) ≤ M * sqrt g → (Q : ℝ) ≤ (g : ℝ) ^ σ →
      (n + 1 : ℝ) * (((3 * C₀ * Q : ℕ) : ℝ) ^ D₀) / (g : ℝ) ≤ 1 / 2 := by
  let C := max (3 * C₀) D₀
  filter_upwards [critical_record_genus_domain_nat (2 * M) σ C (by positivity) hsmall,
    eventually_ge_atTop 1] with g hg hg1
  intro n Q hQ hn hQg
  have hCpos : 1 ≤ C := hD.trans (le_max_right _ _)
  have hbase : (1 : ℝ) ≤ (C * Q : ℕ) := by exact_mod_cast (show 1 ≤ C * Q by nlinarith)
  have hpow : (((3 * C₀ * Q : ℕ) : ℝ) ^ D₀) ≤ ((C * Q : ℕ) : ℝ) ^ C := by
    calc
      _ ≤ ((C * Q : ℕ) : ℝ) ^ D₀ := by
        gcongr
        exact_mod_cast (show 3 * C₀ ≤ C from le_max_left _ _)
      _ ≤ _ := pow_le_pow_right₀ hbase (le_max_right _ _)
  have hnc : ((2 * n + 1 : ℕ) + 1 : ℝ) ≤ (2 * M) * sqrt g := by
    push_cast
    nlinarith
  have hh := hg (2 * n + 1) Q hnc hQg
  have hm := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 2 * (n + 1 : ℝ))
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  apply (div_le_iff₀ hg0).mpr
  push_cast at hh hm ⊢
  nlinarith

end WP.V5.Spectral
