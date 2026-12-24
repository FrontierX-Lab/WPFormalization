import Papers.WP.Proof.Probability.FinitePoissonPointMeasure
import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.CapScoreCount
import Papers.WP.Proof.RandomGeometry.GeneralPlanarWindowPointCounts
import Papers.WP.Proof.Probability.PointMeasureAddition
import Papers.WP.Proof.Probability.PointMeasureCountInterfaces

/-! The original cap-score point measure on the half-line. Each term is
a fixed cusp type with its exact physical score scale. -/

noncomputable section
set_option autoImplicit false
universe u v w

namespace WP.V5.Stage1.PruningCapScoreComparison

open Set MeasureTheory WP.External WP.Probability WP.RandomGeometry
open WP.V5.DenseGeometry WP.V5.EndpointWaists WP.V5.DenseCapCount
open scoped NNReal ENNReal BigOperators

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G) {g n : ℕ}

private lemma pointMeasureAdd_prefix_count (ξ η : PointMeasure ℝ≥0) (t : ℝ≥0) :
    (pointMeasureAdd ξ η).count ℝ≥0 (nnrealPrefixWindow t) =
      ξ.count ℝ≥0 (nnrealPrefixWindow t) + η.count ℝ≥0 (nnrealPrefixWindow t) := by
  apply Nat.cast_injective (R := ℝ≥0∞)
  rw [Nat.cast_add, ← PointMeasure.count_spec, ← PointMeasure.count_spec, ← PointMeasure.count_spec]
  exact Measure.add_apply _ _ _

open Classical in
private def capScoreSum (X : G.Moduli g n (fun _ => 0)) (marks : Set ℝ)
    (hS : 0 < denseS P g n) : ℕ → PointMeasure ℝ≥0
  | 0 => emptyPointMeasure
  | j + 1 => if capMark g n (j + 2) ∈ marks then
      pointMeasureAdd (capScoreSum X marks hS j)
        (planarLengthPointMeasure H X (denseS P g n / ((j : ℝ) + 1))
          (div_pos hS (by positivity)) (j + 2))
    else capScoreSum X marks hS j

/-- A genuine locally finite score process, counting the physical waists
with their original multiplicities. The mark restriction can be arbitrary. -/
def originalCapScorePoint (X : G.Moduli g n (fun _ => 0)) (marks : Set ℝ) : PointMeasure ℝ≥0 :=
  if hS : 0 < denseS P g n then capScoreSum H X marks hS (n - 1) else emptyPointMeasure

open Classical in
private theorem capScoreSum_prefix_count (X : G.Moduli g n (fun _ => 0)) (marks : Set ℝ)
    (hS : 0 < denseS P g n) (t : ℝ≥0) (J : ℕ) :
    (capScoreSum H X marks hS J).count ℝ≥0 (nnrealPrefixWindow t) =
      ∑ j ∈ Finset.range J, if capMark g n (j + 2) ∈ marks then
        H.planarCount X (j + 2) (capScoreRadius P g n (j + 2) t) else 0 := by
  classical
  induction J with
  | zero => simp [capScoreSum, emptyPointMeasure_count]
  | succ j ih =>
    rw [capScoreSum, Finset.sum_range_succ]
    by_cases hm : capMark g n (j + 2) ∈ marks
    · simp only [hm, ite_true, pointMeasureAdd_prefix_count, ih]
      rw [planarLengthPointMeasure_prefix_count]
      congr 2
      unfold capScoreRadius
      push_cast
      rw [div_div_eq_mul_div]
      congr 1
      ring
    · simp only [hm, ite_false, ih, add_zero]

theorem originalCapScorePoint_prefix_count (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (marks : Set ℝ) (t : ℝ≥0) :
    (originalCapScorePoint H X marks).count ℝ≥0 (nnrealPrefixWindow t) =
      capScoreCount H X t marks := by
  have hS := (dense_parameters_positive P g n hg hn).2.2.2.2
  rw [originalCapScorePoint, dite_eq_left hS, capScoreSum_prefix_count, capScoreCount,
    capScoreMarkIndices, Finset.sum_filter]

theorem originalCapScorePoint_aemeasurable (hg : 1 ≤ g) (hn : 2 ≤ n) (marks : Set ℝ)
    (μ : Measure (G.Moduli g n (fun _ => 0))) :
    AEMeasurable (fun X => originalCapScorePoint H X marks) μ := by
  apply pointMeasure_nnreal_aemeasurable_of_prefix_counts_proved μ
  intro t
  simp_rw [originalCapScorePoint_prefix_count H hg hn]
  exact (capScoreCount_measurable H g n t marks).aemeasurable

end WP.V5.Stage1.PruningCapScoreComparison
