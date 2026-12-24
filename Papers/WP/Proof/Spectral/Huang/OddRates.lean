import Papers.WP.Proof.Spectral.Huang.Detector.FixedBumpPositive

/-! Cubic error and truncation estimates for the actual cusp count. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.OriginalDetector

open NormalSourceMean DetectorProof CriticalMeanProof Filter Real
open scoped _root_.Topology

theorem cube_rapid_cost (e : ℕ → ℝ) (he : ∀ q, 0 ≤ e q)
    (rapid : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → e q ≤ C / (q : ℝ)^k)
    (σ : ℝ) (hσ : 0 < σ) :
    Tendsto (fun g : ℕ => (g : ℝ)^3 * e (huangPowerDegree σ g)) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / σ)
  have hkσ : 3 < σ * k := by
    have hh := (div_lt_iff₀ hσ).mp hk
    nlinarith
  obtain ⟨C, hC, hrapid⟩ := rapid k
  have hpower : Tendsto (fun g : ℕ => (g : ℝ) ^ (3 - σ * k)) atTop (𝓝 0) := by
    have hp : 0 < σ * k - 3 := by linarith
    have hh := (tendsto_rpow_neg_atTop hp).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop)
    convert hh using 1
    funext g
    congr 1
    ring
  have hlim := hpower.const_mul (C * (2 : ℝ) ^ k)
  simp only [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun g => mul_nonneg (by positivity) (he _))) _ hlim
  filter_upwards [huangPowerDegree_lower σ hσ,
    (huangPowerDegree_tendsto σ hσ).eventually (eventually_ge_atTop 1), eventually_ge_atTop 1]
    with g hlow hQ hg
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  calc
    _ ≤ (g : ℝ)^3 * (C / (huangPowerDegree σ g : ℝ)^k) :=
      mul_le_mul_of_nonneg_left (hrapid _ hQ) (by positivity)
    _ ≤ (g : ℝ)^3 * (C / ((g : ℝ)^σ / 2)^k) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_left hC (by positivity)
      gcongr
    _ = _ := by
      rw [div_pow, ← rpow_mul_natCast hg0.le, rpow_sub hg0]
      field_simp [(rpow_pos_of_pos hg0 (σ * k)).ne']
      norm_num
      exact mul_comm _ _

theorem truncation_decay (L σ : ℝ) (hL : 1 ≤ L) (hσ : 0 < σ) :
    Tendsto (fun g : ℕ => (g : ℝ) / truncationHeight L (huangPowerDegree σ g))
      atTop (𝓝 0) := by
  have h := cube_rapid_cost (fun q => (truncationHeight L q)⁻¹)
    (by intro q; unfold truncationHeight; positivity) (by
      intro k
      refine ⟨k.factorial, by positivity, ?_⟩
      intro q hq
      have hq' : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hd : 0 < truncationHeight L q := by unfold truncationHeight; positivity
      have h₀ : (q : ℝ)^k / k.factorial ≤ truncationHeight L q := by
        apply (pow_div_factorial_le_exp _ hq'.le _).trans
        unfold truncationHeight
        exact (exp_le_exp.mpr (le_mul_of_one_le_left hq'.le hL)).trans
          (le_mul_of_one_le_left (exp_pos _).le (by norm_num))
      rw [inv_eq_one_div, div_le_div_iff₀ hd (by positivity), one_mul, mul_comm]
      exact (div_le_iff₀ (by positivity : 0 < (k.factorial : ℝ))).mp h₀) σ hσ
  refine squeeze_zero' (Eventually.of_forall fun g => by unfold truncationHeight; positivity) ?_ h
  filter_upwards [eventually_ge_atTop 1] with g hg
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by exact_mod_cast hg : (1 : ℝ) ≤ g) (by decide)) (by
      unfold truncationHeight
      positivity)

end WP.V5.Spectral.OriginalDetector
