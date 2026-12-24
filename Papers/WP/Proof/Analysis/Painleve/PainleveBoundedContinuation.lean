import Papers.WP.Proof.Analysis.Painleve.PainleveAnalyticGluing

noncomputable section
namespace WP.Analysis.PainleveLocal
open Set
open scoped NNReal

/-- A uniform extension radius from a bound on the two Cauchy data near a finite point. -/
def continuationRadius (q : ℂ) (M : ℝ) : ℝ := 1 / (8 * (2 + ‖q‖ + 2 * M))

theorem continuationRadius_pos (q : ℂ) {M : ℝ} (hM : 0 ≤ M) :
    0 < continuationRadius q M := by
  unfold continuationRadius
  positivity

theorem continuationRadius_le_one (q : ℂ) {M : ℝ} (hM : 0 ≤ M) :
    continuationRadius q M ≤ 1 := by
  unfold continuationRadius
  apply (div_le_iff₀ (by positivity : 0 < 8 * (2 + ‖q‖ + 2 * M))).2
  nlinarith [norm_nonneg q]

/-- Near a bounded finite endpoint the already constructed Taylor disk has a
uniform radius, independent of the point from which it is recentered. -/
theorem two_continuationRadius_le_radius {q z a b : ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hz : dist q z < continuationRadius q M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    2 * continuationRadius q M ≤ (radius z a b : ℝ) := by
  have hz1 : dist q z < 1 := lt_of_lt_of_le hz (continuationRadius_le_one q hM)
  have hzNorm : ‖z‖ ≤ ‖q‖ + 1 := by
    have h := norm_le_norm_add_norm_sub q z
    rw [← dist_eq_norm] at h
    linarith
  have hscale : scale z a b ≤ 2 + ‖q‖ + 2 * M := by
    unfold scale
    linarith
  have hD : 0 < 2 + ‖q‖ + 2 * M := by positivity
  calc
    2 * continuationRadius q M = 1 / (4 * (2 + ‖q‖ + 2 * M)) := by
      unfold continuationRadius
      field_simp
      ring
    _ ≤ 1 / (4 * scale z a b) :=
      one_div_le_one_div_of_le (by have := scale_pos z a b; positivity) (by linarith)
    _ = (radius z a b : ℝ) := by change 1 / _ = _⁻¹; rw [one_div]

/-- An actual holomorphic continuation across any finite closure point with
bounded value and derivative on the old open convex domain. No endpoint limit,
pre-existing continuation, meromorphicity, or sectorial asymptotics is assumed. -/
theorem exists_extension_of_bounded_data {u : ℂ → ℂ} {U : Set ℂ} {q : ℂ} {M : ℝ}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hq : q ∈ closure U) (hM : 0 ≤ M)
    (hu : AnalyticOnNhd ℂ u U)
    (huode : ∀ z ∈ U, deriv (deriv u) z = 6 * u z ^ 2 - 6 * z)
    (hbound : ∀ z ∈ U ∩ Metric.ball q 1, ‖u z‖ ≤ M ∧ ‖deriv u z‖ ≤ M) :
    ∃ v : ℂ → ℂ,
      AnalyticOnNhd ℂ v (Metric.ball q (continuationRadius q M)) ∧
      (∀ z ∈ Metric.ball q (continuationRadius q M),
        deriv (deriv v) z = 6 * v z ^ 2 - 6 * z) ∧
      EqOn u v (U ∩ Metric.ball q (continuationRadius q M)) := by
  obtain ⟨z₀, hz₀U, hz₀q⟩ := Metric.mem_closure_iff.mp hq _ (continuationRadius_pos q hM)
  have hz₀one : z₀ ∈ Metric.ball q 1 := by
    rw [Metric.mem_ball, dist_comm]
    exact lt_of_lt_of_le hz₀q (continuationRadius_le_one q hM)
  obtain ⟨ha, hb⟩ := hbound z₀ ⟨hz₀U, hz₀one⟩
  have hrad := two_continuationRadius_le_radius hM hz₀q ha hb
  have hsub : Metric.ball q (continuationRadius q M) ⊆
      Metric.ball z₀ (radius z₀ (u z₀) (deriv u z₀)) :=
    Metric.ball_subset_ball' (by linarith)
  refine ⟨solution z₀ (u z₀) (deriv u z₀),
    (solution_analytic z₀ (u z₀) (deriv u z₀)).mono hsub,
    fun z hz => solution_ode (hsub hz), ?_⟩
  exact fun z hz => (solution_eqOn_convex_overlap hU hUc hz₀U hu huode)
    ⟨hz.1, hsub hz.2⟩

/-- The continuation can be glued to the whole old domain as one actual function
that retains the original values, analyticity and differential equation. -/
theorem exists_union_extension_of_bounded_data {u : ℂ → ℂ} {U : Set ℂ} {q : ℂ} {M : ℝ}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hq : q ∈ closure U) (hM : 0 ≤ M)
    (hu : AnalyticOnNhd ℂ u U)
    (huode : ∀ z ∈ U, deriv (deriv u) z = 6 * u z ^ 2 - 6 * z)
    (hbound : ∀ z ∈ U ∩ Metric.ball q 1, ‖u z‖ ≤ M ∧ ‖deriv u z‖ ≤ M) :
    ∃ v : ℂ → ℂ,
      AnalyticOnNhd ℂ v (U ∪ Metric.ball q (continuationRadius q M)) ∧
      (∀ z ∈ U ∪ Metric.ball q (continuationRadius q M),
        deriv (deriv v) z = 6 * v z ^ 2 - 6 * z) ∧ EqOn v u U := by
  obtain ⟨v, hv, hve, he⟩ := exists_extension_of_bounded_data hU hUc hq hM hu huode hbound
  exact ⟨glue U u v, glue_analytic hU Metric.isOpen_ball he hu hv,
    glue_ode hU Metric.isOpen_ball he huode hve, glue_eqOn_left U u v⟩

end WP.Analysis.PainleveLocal
