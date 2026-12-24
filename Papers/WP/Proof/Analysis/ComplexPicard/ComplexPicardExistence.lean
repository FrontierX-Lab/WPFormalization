import Papers.WP.Proof.Analysis.ComplexPicard.ComplexPicardLimit

noncomputable section
namespace WP.Analysis.ComplexPicard
open Filter
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Quantitative complex Picard existence for an entire vector field. The solution
is the actual convergent Picard sum, with the prescribed initial value and disk. -/
theorem exists_analytic_solution (F : ℂ × E → E) (hF : Differentiable ℂ F)
    (z₀ : ℂ) (w₀ : E) {r R M : ℝ} {K : ℝ≥0}
    (hr : 0 < r) (hM : 0 ≤ M) (hMR : r * M ≤ R) (hKr : r * K < 1)
    (hbound : ∀ z ∈ Metric.closedBall z₀ r, ∀ w ∈ Metric.closedBall w₀ R, ‖F (z, w)‖ ≤ M)
    (hLip : ∀ z ∈ Metric.closedBall z₀ r, LipschitzOnWith K (fun w => F (z, w)) (Metric.closedBall w₀ R)) :
    ∃ u : ℂ → E, u z₀ = w₀ ∧ AnalyticOnNhd ℂ u (Metric.ball z₀ r) ∧
      (∀ z ∈ Metric.closedBall z₀ r, u z ∈ Metric.closedBall w₀ R) ∧
      ∀ z ∈ Metric.ball z₀ r, HasDerivAt u (F (z, u z)) z := by
  exact ⟨solution F hF z₀ w₀, solution_initial F hF z₀ w₀,
    solution_analytic F hF z₀ w₀ hr hM hMR hKr hbound hLip,
    fun _ hz => solution_mem_closedBall F hF z₀ w₀ hr hM hMR hKr hbound hLip hz,
    fun _ hz => solution_hasDerivAt F hF z₀ w₀ hr hM hMR hKr hbound hLip hz⟩

theorem comparison_approximation_bound (F : ℂ × E → E) (hF : Differentiable ℂ F)
    (z₀ : ℂ) (w₀ : E) {r R M : ℝ} {K : ℝ≥0}
    (hr : 0 < r) (hM : 0 ≤ M) (hMR : r * M ≤ R)
    (hbound : ∀ z ∈ Metric.closedBall z₀ r, ∀ w ∈ Metric.closedBall w₀ R, ‖F (z, w)‖ ≤ M)
    (hLip : ∀ z ∈ Metric.closedBall z₀ r, LipschitzOnWith K (fun w => F (z, w)) (Metric.closedBall w₀ R))
    {v : ℂ → E} (hv₀ : v z₀ = w₀)
    (hv : ∀ z ∈ Metric.ball z₀ r, HasDerivAt v (F (z, v z)) z)
    (hvb : ∀ z ∈ Metric.ball z₀ r, v z ∈ Metric.closedBall w₀ R)
    (n : ℕ) : ∀ z ∈ Metric.ball z₀ r,
      ‖v z - approximation F hF z₀ w₀ n z‖ ≤ R * (r * K) ^ n := by
  have hR : 0 ≤ R := (mul_nonneg hr.le hM).trans hMR
  have hmem := approximation_mem_closedBall F hF z₀ w₀ hr hM hMR hbound
  induction n with
  | zero =>
    intro z hz
    simpa [Metric.mem_closedBall, dist_eq_norm] using hvb z hz
  | succ n ih =>
    let d : ℂ → E := fun z => v z - approximation F hF z₀ w₀ (n + 1) z
    have hd : ∀ z ∈ Metric.ball z₀ r,
        HasDerivAt d (F (z, v z) - F (z, approximation F hF z₀ w₀ n z)) z := by
      intro z hz
      exact (hv z hz).sub (approximation_succ_hasDerivAt F hF z₀ w₀ n z)
    have hb : ∀ z ∈ Metric.ball z₀ r, ‖deriv d z‖ ≤ K * (R * (r * K) ^ n) := by
      intro z hz
      rw [(hd z hz).deriv]
      have h := (hLip z (Metric.ball_subset_closedBall hz)).dist_le_mul
        _ (hvb z hz) _ (hmem n z (Metric.ball_subset_closedBall hz))
      simp only [dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_left (ih z hz) K.coe_nonneg)
    intro z hz
    have h := (convex_ball z₀ r).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (hd x hx).differentiableAt) hb (Metric.mem_ball_self hr) hz
    have hd₀ : d z₀ = 0 := by simp [d, hv₀]
    rw [hd₀, sub_zero] at h
    calc
      _ ≤ K * (R * (r * K) ^ n) * ‖z - z₀‖ := h
      _ ≤ K * (R * (r * K) ^ n) * r := by
        apply mul_le_mul_of_nonneg_left
          (by simpa [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hz).le)
        positivity
      _ = R * (r * K) ^ (n + 1) := by ring

/-- Uniqueness on the entire prescribed disk among solutions with the same
initial value taking values in the prescribed state ball. -/
theorem eqOn_solution (F : ℂ × E → E) (hF : Differentiable ℂ F)
    (z₀ : ℂ) (w₀ : E) {r R M : ℝ} {K : ℝ≥0}
    (hr : 0 < r) (hM : 0 ≤ M) (hMR : r * M ≤ R) (hKr : r * K < 1)
    (hbound : ∀ z ∈ Metric.closedBall z₀ r, ∀ w ∈ Metric.closedBall w₀ R, ‖F (z, w)‖ ≤ M)
    (hLip : ∀ z ∈ Metric.closedBall z₀ r, LipschitzOnWith K (fun w => F (z, w)) (Metric.closedBall w₀ R))
    {v : ℂ → E} (hv₀ : v z₀ = w₀)
    (hv : ∀ z ∈ Metric.ball z₀ r, HasDerivAt v (F (z, v z)) z)
    (hvb : ∀ z ∈ Metric.ball z₀ r, v z ∈ Metric.closedBall w₀ R) :
    Set.EqOn v (solution F hF z₀ w₀) (Metric.ball z₀ r) := by
  intro z hz
  have ha := (approximation_tendstoUniformlyOn F hF z₀ w₀ hr hM hMR hKr hbound hLip).tendsto_at
    (Metric.ball_subset_closedBall hz)
  have hnorm : Tendsto (fun n => ‖v z - approximation F hF z₀ w₀ n z‖) atTop
      (𝓝 ‖v z - solution F hF z₀ w₀ z‖) := (tendsto_const_nhds.sub ha).norm
  have hgeo : Tendsto (fun n : ℕ => R * (r * K) ^ n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hKr)
  have hle := le_of_tendsto_of_tendsto hnorm hgeo
    (Eventually.of_forall fun n => comparison_approximation_bound F hF z₀ w₀ hr hM hMR hbound hLip
      hv₀ hv hvb n z hz)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end WP.Analysis.ComplexPicard
