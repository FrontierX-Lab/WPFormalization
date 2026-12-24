import Papers.WP.Proof.Analysis.Painleve.PainleveBoundedContinuation
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace WP.Analysis.PainleveLocal
open Set

/-- On a convex unit neighborhood, the PI equation turns a bound on the value
into a bound on the derivative. The estimate uses an actual interior Cauchy datum. -/
theorem derivative_bound_of_value_bound {u : ℂ → ℂ} {U : Set ℂ} {q p : ℂ} {M : ℝ}
    (hUc : Convex ℝ U) (hp : p ∈ U ∩ Metric.ball q 1) (_hM : 0 ≤ M)
    (hu : AnalyticOnNhd ℂ u U)
    (huode : ∀ z ∈ U, deriv (deriv u) z = 6 * u z ^ 2 - 6 * z)
    (hbound : ∀ z ∈ U ∩ Metric.ball q 1, ‖u z‖ ≤ M) :
    ∀ z ∈ U ∩ Metric.ball q 1,
      ‖deriv u z‖ ≤ ‖deriv u p‖ + 2 * (6 * M ^ 2 + 6 * (‖q‖ + 1)) := by
  let C : ℝ := 6 * M ^ 2 + 6 * (‖q‖ + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hdd : ∀ z ∈ U ∩ Metric.ball q 1, ‖deriv (deriv u) z‖ ≤ C := by
    intro z hz
    have hzq : ‖z‖ ≤ ‖q‖ + 1 := by
      have h := norm_le_norm_add_norm_sub q z
      have hz1 : dist q z < 1 := by simpa only [Metric.mem_ball, dist_comm] using hz.2
      rw [← dist_eq_norm] at h
      linarith
    rw [huode z hz.1]
    calc
      _ ≤ ‖(6 : ℂ) * u z ^ 2‖ + ‖(6 : ℂ) * z‖ := norm_sub_le _ _
      _ = 6 * ‖u z‖ ^ 2 + 6 * ‖z‖ := by simp [norm_pow]
      _ ≤ C := by dsimp [C]; gcongr; exact hbound z hz
  intro z hz
  have hd := (hUc.inter (convex_ball q 1)).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (hu w hw.1).deriv.differentiableAt) hdd hp hz
  have hdist : ‖z - p‖ ≤ 2 := by
    rw [← dist_eq_norm]
    have hz1 := Metric.mem_ball.mp hz.2
    have hp1 := Metric.mem_ball.mp hp.2
    have ht := dist_triangle z q p
    rw [dist_comm q p] at ht
    linarith
  have htri := norm_le_norm_add_norm_sub (deriv u p) (deriv u z)
  rw [norm_sub_rev] at htri
  calc
    _ ≤ ‖deriv u p‖ + C * ‖z - p‖ := by linarith
    _ ≤ ‖deriv u p‖ + 2 * C := by nlinarith

/-- Bounded actual PI solutions extend holomorphically across finite closure
points of open convex domains. A bound on the derivative is derived, not assumed. -/
theorem exists_union_extension_of_bounded_value {u : ℂ → ℂ} {U : Set ℂ} {q : ℂ} {M : ℝ}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hq : q ∈ closure U) (hM : 0 ≤ M)
    (hu : AnalyticOnNhd ℂ u U)
    (huode : ∀ z ∈ U, deriv (deriv u) z = 6 * u z ^ 2 - 6 * z)
    (hbound : ∀ z ∈ U ∩ Metric.ball q 1, ‖u z‖ ≤ M) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : ℂ → ℂ,
      AnalyticOnNhd ℂ v (U ∪ Metric.ball q r) ∧
      (∀ z ∈ U ∪ Metric.ball q r, deriv (deriv v) z = 6 * v z ^ 2 - 6 * z) ∧
      EqOn v u U := by
  obtain ⟨p, hpU, hpq⟩ := Metric.mem_closure_iff.mp hq 1 zero_lt_one
  have hp : p ∈ U ∩ Metric.ball q 1 := ⟨hpU, by simpa [Metric.mem_ball, dist_comm] using hpq⟩
  let B : ℝ := M + ‖deriv u p‖ + 2 * (6 * M ^ 2 + 6 * (‖q‖ + 1))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hboth : ∀ z ∈ U ∩ Metric.ball q 1, ‖u z‖ ≤ B ∧ ‖deriv u z‖ ≤ B := by
    intro z hz
    have hv := hbound z hz
    have hd := derivative_bound_of_value_bound hUc hp hM hu huode hbound z hz
    dsimp [B]
    constructor
    · nlinarith [norm_nonneg (deriv u p), norm_nonneg q, sq_nonneg M]
    · linarith
  exact ⟨continuationRadius q B, continuationRadius_pos q hB,
    exists_union_extension_of_bounded_data hU hUc hq hB hu huode hboth⟩

/-- Local boundedness in any positive neighborhood suffices. The output is an
actual extension of the entire original branch, not merely of a restricted germ. -/
theorem exists_union_extension_of_locally_bounded_value
    {u : ℂ → ℂ} {U : Set ℂ} {q : ℂ} {M R : ℝ}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hq : q ∈ closure U) (hM : 0 ≤ M) (hR : 0 < R)
    (hu : AnalyticOnNhd ℂ u U)
    (huode : ∀ z ∈ U, deriv (deriv u) z = 6 * u z ^ 2 - 6 * z)
    (hbound : ∀ z ∈ U ∩ Metric.ball q R, ‖u z‖ ≤ M) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : ℂ → ℂ,
      AnalyticOnNhd ℂ v (U ∪ Metric.ball q r) ∧
      (∀ z ∈ U ∪ Metric.ball q r, deriv (deriv v) z = 6 * v z ^ 2 - 6 * z) ∧
      EqOn v u U := by
  let W : Set ℂ := U ∩ Metric.ball q R
  have hqW : q ∈ closure W := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨z, hzU, hzq⟩ := Metric.mem_closure_iff.mp hq (min ε R) (lt_min hε hR)
    refine ⟨z, ⟨hzU, ?_⟩, lt_of_lt_of_le hzq (min_le_left _ _)⟩
    rw [Metric.mem_ball, dist_comm]
    exact lt_of_lt_of_le hzq (min_le_right _ _)
  obtain ⟨r, hr, v, hv, hvode, hveq⟩ := exists_union_extension_of_bounded_value
    (hU.inter Metric.isOpen_ball) (hUc.inter (convex_ball q R)) hqW hM
    (hu.mono inter_subset_left) (fun z hz => huode z hz.1)
    (fun z hz => hbound z hz.1)
  have hvr : AnalyticOnNhd ℂ v (Metric.ball q (min r R)) :=
    hv.mono ((Metric.ball_subset_ball (min_le_left r R)).trans subset_union_right)
  have hiver : ∀ z ∈ Metric.ball q (min r R), deriv (deriv v) z = 6 * v z ^ 2 - 6 * z :=
    fun z hz => hvode z (Or.inr (Metric.ball_subset_ball (min_le_left r R) hz))
  have he : EqOn u v (U ∩ Metric.ball q (min r R)) := by
    intro z hz
    exact (hveq ⟨hz.1, Metric.ball_subset_ball (min_le_right r R) hz.2⟩).symm
  exact ⟨min r R, lt_min hr hR, glue U u v,
    glue_analytic hU Metric.isOpen_ball he hu hvr,
    glue_ode hU Metric.isOpen_ball he huode hiver, glue_eqOn_left U u v⟩

/-- A finite point that obstructs holomorphic PI continuation forces unbounded
values in every relative neighborhood. This does not classify the singularity as a pole. -/
theorem values_unbounded_of_no_extension {u : ℂ → ℂ} {U : Set ℂ} {q : ℂ}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hq : q ∈ closure U)
    (hu : AnalyticOnNhd ℂ u U)
    (huode : ∀ z ∈ U, deriv (deriv u) z = 6 * u z ^ 2 - 6 * z)
    (hno : ¬ ∃ r : ℝ, 0 < r ∧ ∃ v : ℂ → ℂ,
      AnalyticOnNhd ℂ v (U ∪ Metric.ball q r) ∧
      (∀ z ∈ U ∪ Metric.ball q r, deriv (deriv v) z = 6 * v z ^ 2 - 6 * z) ∧
      EqOn v u U) :
    ∀ R : ℝ, 0 < R → ∀ M : ℝ, 0 ≤ M →
      ∃ z ∈ U ∩ Metric.ball q R, M < ‖u z‖ := by
  intro R hR M hM
  by_contra hn
  push Not at hn
  exact hno (exists_union_extension_of_locally_bounded_value hU hUc hq hM hR hu huode hn)

end WP.Analysis.PainleveLocal
