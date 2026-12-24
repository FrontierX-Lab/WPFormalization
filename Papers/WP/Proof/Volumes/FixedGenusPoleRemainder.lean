import Papers.WP.Proof.Volumes.FixedGenusCirclePole
import Papers.WP.Proof.Volumes.FixedGenusBoundaryCritical

/-! One-order improvement for a critical numerator vanishing at the fold. -/

noncomputable section
open Set Filter
open scoped Topology
namespace WP.FixedGenus
open WP.Analysis

lemma criticalRootParameter_norm_pow (z : ℂ) (m : ℕ) :
    ‖criticalRootParameter z‖ ^ m = ‖1 - z / (xCritical : ℂ)‖ ^ ((m : ℝ) / 2) := by
  rw [criticalRootParameter, complex_sqrt_norm_eq, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  ring

private theorem critical_amplitude_pole_bound (f A B : ℂ → ℂ) (k j : ℕ)
    (hj : j ≤ k) (hB : AnalyticAt ℂ B 0) (hfactor : A =ᶠ[𝓝 0] fun t => t ^ j * B t)
    (hlocal : ∃ η : ℝ, 0 < η ∧ ∀ z : ℂ, ‖z‖ < xCritical → ‖z - (xCritical : ℂ)‖ < η →
      criticalRootParameter z ^ k * f z = A (criticalRootParameter z))
    (houter : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
      ∀ z : ℂ, ‖z‖ < xCritical → η ≤ ‖z - (xCritical : ℂ)‖ → ‖f z‖ ≤ C) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖z‖ < xCritical →
      ‖f z‖ ≤ C * (1 + ‖1 - z / (xCritical : ℂ)‖ ^ (-(((k - j : ℕ) : ℝ) / 2))) := by
  obtain ⟨η₀, hη₀, hlocal⟩ := hlocal
  let M : ℝ := ‖B 0‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hbound : ∀ᶠ t : ℂ in 𝓝 0, A t = t ^ j * B t ∧ ‖B t‖ < M := by
    filter_upwards [hfactor, hB.continuousAt.norm.tendsto.eventually
      (eventually_lt_nhds (show ‖B 0‖ < M by dsimp [M]; linarith))] with t hf ht
    exact ⟨hf, ht⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hbound
  let η := min η₀ (xCritical * r ^ 2)
  have hη : 0 < η := lt_min hη₀ (mul_pos critical_x_pos (sq_pos_of_pos hr))
  obtain ⟨C, hC, hout⟩ := houter η hη
  let α := ((k - j : ℕ) : ℝ) / 2
  refine ⟨M + C, add_pos hM hC, ?_⟩
  intro z hz
  let t := criticalRootParameter z
  have ht : t ≠ 0 := criticalRootParameter_ne_zero z hz
  have hgap : 0 < ‖1 - z / (xCritical : ℂ)‖ := by
    have h := norm_pos_iff.mpr (pow_ne_zero 2 ht)
    simpa only [t, criticalRootParameter_sq] using h
  have hw : 0 ≤ ‖1 - z / (xCritical : ℂ)‖ ^ (-α) := Real.rpow_nonneg hgap.le _
  by_cases hnear : ‖z - (xCritical : ℂ)‖ < η
  · have htnear : ‖t‖ < r := criticalRootParameter_small z r hr
      (hnear.trans_le (min_le_right _ _))
    obtain ⟨hAB, hBM⟩ := hball (by simpa only [dist_zero_right] using htnear)
    have he := hlocal z hz (hnear.trans_le (min_le_left _ _))
    change t ^ k * f z = A t at he
    rw [hAB, show k = j + (k - j) by omega, pow_add, mul_assoc] at he
    have he' : t ^ (k - j) * f z = B t := mul_left_cancel₀ (pow_ne_zero _ ht) he
    have hn := congrArg norm he'
    rw [norm_mul, norm_pow, criticalRootParameter_norm_pow] at hn
    have hsmall : ‖f z‖ ≤ M * ‖1 - z / (xCritical : ℂ)‖ ^ (-α) := by
      rw [Real.rpow_neg hgap.le]
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hgap _)).mpr
      rw [mul_comm, hn]
      exact hBM.le
    nlinarith [mul_nonneg hC.le hw]
  · exact (hout z hz (le_of_not_gt hnear)).trans (by nlinarith [mul_nonneg (add_nonneg hM.le hC.le) hw])


/-- A factor of order `j` reduces the pole order in the square-root variable. -/
theorem factored_critical_amplitude_coefficients (f A B : ℂ → ℂ) (k j : ℕ)
    (hj : j ≤ k) (hα : 3 / 4 ≤ ((k - j : ℕ) : ℝ) / 2)
    (hB : AnalyticAt ℂ B 0) (hfactor : A =ᶠ[𝓝 0] fun t => t ^ j * B t)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 xCritical))
    (hlocal : ∃ η : ℝ, 0 < η ∧ ∀ z : ℂ, ‖z‖ < xCritical → ‖z - (xCritical : ℂ)‖ < η →
      criticalRootParameter z ^ k * f z = A (criticalRootParameter z))
    (houter : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
      ∀ z : ℂ, ‖z‖ < xCritical → η ≤ ‖z - (xCritical : ℂ)‖ → ‖f z‖ ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ,
      |realCoeff f n| * xCritical ^ n ≤
        D * ((n : ℝ) + 2) ^ (((k - j : ℕ) : ℝ) / 2 - 3 / 4) := by
  obtain ⟨C, hC, hbound⟩ := critical_amplitude_pole_bound f A B k j hj hB hfactor hlocal houter
  exact poleRemainder_coefficient_bound f xCritical C _ critical_x_pos hC hα hf hbound

/-- A vanishing amplitude reduces the cusp-variable pole by one half.
When the reduced pole order exceeds one the full angular gain applies. -/
theorem vanishing_critical_amplitude_coefficients_sharp (f A : ℂ → ℂ) (k : ℕ) (hk : 4 ≤ k)
    (hA : AnalyticAt ℂ A 0) (hA0 : A 0 = 0)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 xCritical))
    (hlocal : ∃ η : ℝ, 0 < η ∧ ∀ z : ℂ, ‖z‖ < xCritical → ‖z - (xCritical : ℂ)‖ < η →
      criticalRootParameter z ^ k * f z = A (criticalRootParameter z))
    (houter : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
      ∀ z : ℂ, ‖z‖ < xCritical → η ≤ ‖z - (xCritical : ℂ)‖ → ‖f z‖ ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ,
      |realCoeff f n| * xCritical ^ n ≤
        D * ((n : ℝ) + 2) ^ (((k - 1 : ℕ) : ℝ) / 2 - 1) := by
  obtain ⟨B, hB, _, hfactor⟩ := complex_analytic_linear_factor A hA hA0
  have hthree : (3 : ℝ) ≤ (k - 1 : ℕ) := by exact_mod_cast (show 3 ≤ k - 1 by omega)
  have hfactor' : A =ᶠ[𝓝 0] fun t => t ^ 1 * B t := by
    simp only [pow_one]; exact hfactor
  obtain ⟨C, hC, hbound⟩ := critical_amplitude_pole_bound f A B k 1 (by omega) hB hfactor' hlocal houter
  exact poleRemainder_coefficient_bound_sharp f xCritical C _ critical_x_pos hC (by linarith) hf hbound

/-- After the constant term is subtracted, an analytic numerator vanishing
at the fold has its pole reduced by a half-power in the cusp variable. -/
theorem vanishing_critical_amplitude_coefficients (f A : ℂ → ℂ) (k : ℕ) (hk : 3 ≤ k)
    (hA : AnalyticAt ℂ A 0) (hA0 : A 0 = 0)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 xCritical))
    (hlocal : ∃ η : ℝ, 0 < η ∧ ∀ z : ℂ, ‖z‖ < xCritical → ‖z - (xCritical : ℂ)‖ < η →
      criticalRootParameter z ^ k * f z = A (criticalRootParameter z))
    (houter : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
      ∀ z : ℂ, ‖z‖ < xCritical → η ≤ ‖z - (xCritical : ℂ)‖ → ‖f z‖ ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ,
      |realCoeff f n| * xCritical ^ n ≤
        D * ((n : ℝ) + 2) ^ (((k - 1 : ℕ) : ℝ) / 2 - 3 / 4) := by
  obtain ⟨B, hB, _, hfactor⟩ := complex_analytic_linear_factor A hA hA0
  have htwo : (2 : ℝ) ≤ (k - 1 : ℕ) := by exact_mod_cast (show 2 ≤ k - 1 by omega)
  exact factored_critical_amplitude_coefficients f A B k 1 (by omega) (by linarith) hB
    (by
      change ∀ᶠ t in 𝓝 0, A t = t ^ 1 * B t
      simpa only [pow_one] using hfactor) hf hlocal houter

end WP.FixedGenus
