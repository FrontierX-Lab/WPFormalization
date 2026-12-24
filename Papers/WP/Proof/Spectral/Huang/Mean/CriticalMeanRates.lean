import Papers.WP.Proof.Spectral.Huang.Classical.SmoothApproximationClassical
import Papers.WP.Proof.Spectral.Huang.Mean.CriticalCorrectionLimits
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalCountArithmetic

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CriticalMeanProof
open Real Filter
open scoped _root_.Topology

def huangPowerDegree (σ : ℝ) (g : ℕ) : ℕ := ⌊(g : ℝ) ^ σ⌋₊

lemma huangPowerDegree_tendsto (σ : ℝ) (hσ : 0 < σ) :
    Tendsto (huangPowerDegree σ) atTop atTop := by
  have hr : Tendsto (fun g : ℕ => (g : ℝ) ^ σ) atTop atTop := by
    simpa only [Function.comp_def] using (tendsto_rpow_atTop hσ).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop)
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [hr.eventually (eventually_ge_atTop (N : ℝ))] with g hg
  exact Nat.le_floor hg

lemma huangPowerDegree_upper (σ : ℝ) (g : ℕ) : (huangPowerDegree σ g : ℝ) ≤ (g : ℝ) ^ σ :=
  Nat.floor_le (by positivity)

lemma huangPowerDegree_lower (σ : ℝ) (hσ : 0 < σ) :
    ∀ᶠ g : ℕ in atTop, (g : ℝ) ^ σ / 2 ≤ (huangPowerDegree σ g : ℝ) := by
  have hr : Tendsto (fun g : ℕ => (g : ℝ) ^ σ) atTop atTop := by
    simpa only [Function.comp_def] using (tendsto_rpow_atTop hσ).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop)
  filter_upwards [hr.eventually (eventually_ge_atTop (2 : ℝ))] with g hg
  have hh := Nat.lt_floor_add_one ((g : ℝ) ^ σ)
  change (g : ℝ) ^ σ < (huangPowerDegree σ g : ℝ) + 1 at hh
  linarith

lemma critical_cusp_envelope (n : ℕ → ℕ) (c M : ℝ)
    (hc : Tendsto (fun g : ℕ => (n g : ℝ) / sqrt g) atTop (𝓝 c)) (hM : c < M) :
    ∀ᶠ g : ℕ in atTop, (n g + 1 : ℝ) ≤ M * sqrt g := by
  have hsqrt : Tendsto (fun g : ℕ => sqrt (g : ℝ)) atTop atTop := by
    simpa only [sqrt_eq_rpow, Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop)
  have hi : Tendsto (fun g : ℕ => 1 / sqrt (g : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsqrt
  have hsum : Tendsto (fun g : ℕ => (n g + 1 : ℝ) / sqrt g) atTop (𝓝 c) := by
    convert hc.add hi using 1
    · funext g; ring
    · simp
  filter_upwards [hsum.eventually (eventually_lt_nhds hM), eventually_ge_atTop 1] with g hg hg1
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  exact ((div_lt_iff₀ (sqrt_pos.mpr hg0)).mp hg).le

lemma critical_cusp_eventually_positive (n : ℕ → ℕ) (c : ℝ) (hc0 : 0 < c)
    (hc : Tendsto (fun g : ℕ => (n g : ℝ) / sqrt g) atTop (𝓝 c)) :
    ∀ᶠ g : ℕ in atTop, 1 ≤ n g := by
  filter_upwards [hc.eventually (eventually_gt_nhds (by linarith : c / 2 < c)),
    eventually_ge_atTop 1] with g hg hg1
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hh : (0 : ℝ) < (n g : ℝ) / sqrt g := by linarith
  have hnum := (lt_div_iff₀ (sqrt_pos.mpr hg0)).mp hh
  have hnum' : (0 : ℝ) < n g := by simpa only [zero_mul] using hnum
  have hn : 0 < n g := by exact_mod_cast hnum'
  omega

lemma huangPowerDegree_square_bound (σ : ℝ) (hσ : 2 * σ ≤ 1) :
    ∀ᶠ g : ℕ in atTop, (huangPowerDegree σ g : ℝ) ^ 2 ≤ g := by
  filter_upwards [eventually_ge_atTop 1] with g hg
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  calc
    _ ≤ ((g : ℝ) ^ σ) ^ 2 := by gcongr; exact huangPowerDegree_upper σ g
    _ = (g : ℝ) ^ (2 * σ) := by rw [← rpow_mul_natCast hg0.le]; congr 1; norm_num; ring
    _ ≤ (g : ℝ) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hg1 hσ
    _ = _ := rpow_one _

lemma huang_approximation_power_cost {b : HuangBump} {m : ℕ} {ξ : ℝ → ℝ}
    (a : SmoothPolynomialApproximation b m ξ) (σ : ℝ) (hσ : 0 < σ) :
    Tendsto (fun g : ℕ => (g : ℝ) ^ 2 * a.error (huangPowerDegree σ g)) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / σ)
  have hkσ : 2 < σ * k := by
    have hh := (div_lt_iff₀ hσ).mp hk
    nlinarith
  obtain ⟨C, hC, hrapid⟩ := a.rapid k
  have hpower : Tendsto (fun g : ℕ => (g : ℝ) ^ (2 - σ * k)) atTop (𝓝 0) := by
    have hp : 0 < σ * k - 2 := by linarith
    have hh := (tendsto_rpow_neg_atTop hp).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop)
    convert hh using 1
    funext g
    congr 1
    ring
  have hlim := hpower.const_mul (C * (2 : ℝ) ^ k)
  simp only [mul_zero] at hlim
  apply squeeze_zero' (Filter.Eventually.of_forall (fun g =>
    mul_nonneg (sq_nonneg _) (a.error_nonneg _))) _ hlim
  filter_upwards [huangPowerDegree_lower σ hσ,
    (huangPowerDegree_tendsto σ hσ).eventually (eventually_ge_atTop 1), eventually_ge_atTop 1]
    with g hlow hQ hg
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hδ := hrapid (huangPowerDegree σ g) hQ
  calc
    _ ≤ (g : ℝ) ^ 2 * (C / (huangPowerDegree σ g : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left hδ (sq_nonneg _)
    _ ≤ (g : ℝ) ^ 2 * (C / ((g : ℝ) ^ σ / 2) ^ k) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply div_le_div_of_nonneg_left (by linarith) (by positivity)
      gcongr
    _ = _ := by
      rw [div_pow, ← rpow_mul_natCast hg0.le, rpow_sub hg0]
      field_simp [(rpow_pos_of_pos hg0 (σ * k)).ne']
      norm_num [Real.rpow_two]

end WP.V5.Spectral.CriticalMeanProof
