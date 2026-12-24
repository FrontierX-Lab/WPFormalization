import Papers.WP.Proof.Analysis.Painleve.PainleveLocalAnalytic

/-! A genuine holomorphic local solution of Painlevé I for every finite complex
initial condition.  No asymptotic solution, Stokes data, or external interface is
assumed in this construction. -/
noncomputable section
namespace WP.Analysis.PainleveLocal
open FormalMultilinearSeries
open scoped NNReal ENNReal

theorem solution_hasSum {z₀ a b z : ℂ} (hz : z ∈ Metric.ball z₀ (radius z₀ a b)) :
    HasSum (fun n => coefficient z₀ a b n * (z - z₀) ^ n) (solution z₀ a b z) := by
  have hh : z - z₀ ∈ Metric.eball (0 : ℂ) (radius z₀ a b : ℝ≥0∞) := by
    simpa [Metric.eball_coe, Metric.mem_ball, dist_eq_norm] using hz
  have h := (solution_hasFPowerSeriesOnBall z₀ a b).hasSum hh
  simpa only [ofScalars_apply_eq, smul_eq_mul, add_sub_cancel] using h

theorem solution_summable_norm {z₀ a b z : ℂ}
    (hz : z ∈ Metric.ball z₀ (radius z₀ a b)) :
    Summable (fun n => ‖coefficient z₀ a b n * (z - z₀) ^ n‖) := by
  have hh : z - z₀ ∈ Metric.eball (0 : ℂ) (radius z₀ a b : ℝ≥0∞) := by
    simpa [Metric.eball_coe, Metric.mem_ball, dist_eq_norm] using hz
  have hmem : z - z₀ ∈ Metric.eball (0 : ℂ)
      (ofScalars ℂ (coefficient z₀ a b)).radius :=
    lt_of_lt_of_le hh (radius_le z₀ a b)
  simpa only [ofScalars_apply_eq, smul_eq_mul] using
    (ofScalars ℂ (coefficient z₀ a b)).summable_norm_apply hmem

theorem forcing_hasSum (z₀ w : ℂ) :
    HasSum (fun n => forcing z₀ n * w ^ n) (z₀ + w) := by
  convert (hasSum_ite_eq (0 : ℕ) z₀).add (hasSum_ite_eq (1 : ℕ) w) using 1
  funext n
  by_cases hn₀ : n = 0
  · subst n; simp [forcing]
  by_cases hn₁ : n = 1
  · subst n; simp [forcing]
  · simp [forcing, hn₀, hn₁]

theorem convolution_hasSum {z₀ a b z : ℂ}
    (hz : z ∈ Metric.ball z₀ (radius z₀ a b)) :
    HasSum (fun n => (∑ j : Fin (n + 1),
      coefficient z₀ a b j * coefficient z₀ a b (n - j)) * (z - z₀) ^ n)
      (solution z₀ a b z ^ 2) := by
  have hs := solution_summable_norm hz
  have h := hasSum_sum_range_mul_of_summable_norm hs hs
  rw [(solution_hasSum hz).tsum_eq] at h
  convert h using 1
  · funext n
    rw [Fin.sum_univ_eq_sum_range
      (fun j : ℕ => coefficient z₀ a b j * coefficient z₀ a b (n - j)) (n + 1),
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
    rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hjn]
  · ring

/-- The convergent sum solves exactly the original normalization, at every point
of the explicit open disk. -/
theorem solution_ode {z₀ a b z : ℂ} (hz : z ∈ Metric.ball z₀ (radius z₀ a b)) :
    deriv (deriv (solution z₀ a b)) z = 6 * (solution z₀ a b z) ^ 2 - 6 * z := by
  have hh : z - z₀ ∈ Metric.eball (0 : ℂ) (radius z₀ a b : ℝ≥0∞) := by
    simpa [Metric.eball_coe, Metric.mem_ball, dist_eq_norm] using hz
  have hd := (solution_second_deriv_series z₀ a b).hasSum hh
  simp only [ofScalars_apply_eq, smul_eq_mul, add_sub_cancel] at hd
  have hrhs := (convolution_hasSum hz).mul_left 6 |>.sub
    ((forcing_hasSum z₀ (z - z₀)).mul_left 6)
  simp only [add_sub_cancel] at hrhs
  apply hd.unique
  convert hrhs using 1
  funext n
  rw [coefficient_recursion]
  ring

/-- Existence of an actual local holomorphic solution with arbitrary finite
complex initial data, including zero or negative-real initial coordinates. -/
theorem exists_analytic_solution (z₀ a b : ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∃ u : ℂ → ℂ,
      AnalyticOnNhd ℂ u (Metric.ball z₀ r) ∧ u z₀ = a ∧ deriv u z₀ = b ∧
      ∀ z ∈ Metric.ball z₀ r, deriv (deriv u) z = 6 * u z ^ 2 - 6 * z := by
  refine ⟨radius z₀ a b, radius_pos z₀ a b, solution z₀ a b,
    solution_analytic z₀ a b, solution_value z₀ a b, solution_deriv_value z₀ a b, ?_⟩
  exact fun _ hz => solution_ode hz

end WP.Analysis.PainleveLocal
