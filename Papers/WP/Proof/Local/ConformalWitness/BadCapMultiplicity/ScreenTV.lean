import Papers.WP.Proof.Local.ConformalWitness.NullTransfer
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! The compact-ball TV transfer for a genuinely bounded count. Its
expectation is the finite sum of its measurable threshold probabilities. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter MeasureTheory
open scoped Classical ENNReal Topology
universe u

namespace WP.V5.Local.ConformalWitness.BadCapMultiplicity

open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof

private theorem bounded_count_layer_sum {S : Type u} (N : S → ℕ) (K : ℕ)
    (hBound : ∀ s, N s ≤ K) (s : S) :
    (N s : ℝ) = ∑ j ∈ Finset.range K, {z | j < N z}.indicator (fun _ => (1 : ℝ)) s := by
  have h : (Finset.range K).filter (fun j => j < N s) = Finset.range (N s) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_iff_right_of_imp (fun h => h.trans_le (hBound s))
  simp only [Set.indicator_apply, mem_ofPred_eq, ← Finset.sum_filter, h,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private theorem bounded_count_mean {S : Type u} [MeasurableSpace S]
    (N : S → ℕ) (hN : Measurable N) (K : ℕ) (hBound : ∀ s, N s ≤ K)
    (μ : Measure S) [IsFiniteMeasure μ] :
    (∫ X, (N X : ℝ) ∂μ) = ∑ j ∈ Finset.range K, (μ {z | j < N z}).toReal := by
  have hSet (j : ℕ) : MeasurableSet {z | j < N z} :=
    measurableSet_Ioi.preimage hN
  simp_rw [bounded_count_layer_sum N K hBound]
  rw [integral_finsetSum _ (fun j _ => (integrable_const (1 : ℝ)).indicator (hSet j))]
  exact Finset.sum_congr rfl (fun j _ => integral_indicator_one (hSet j))

private theorem bounded_count_integrable {S : Type u} [MeasurableSpace S]
    (N : S → ℕ) (hN : Measurable N) (K : ℕ) (hBound : ∀ s, N s ≤ K)
    (μ : Measure S) [IsFiniteMeasure μ] : Integrable (fun X => (N X : ℝ)) μ := by
  have hN' := (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hN
  refine (integrable_const (K : ℝ)).mono' hN'.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact_mod_cast hBound s

/-- Transfer of bounded counts under the original event-supremum
distance. -/
theorem bounded_count_mean_tendsto_of_totalVariation {S : Type u} [MeasurableSpace S]
    (N : S → ℕ) (hN : Measurable N) (K : ℕ) (hBound : ∀ s, N s ≤ K)
    (μ : Measure S) (ν : ℕ → Measure S) [IsFiniteMeasure μ] [∀ n, IsFiniteMeasure (ν n)]
    (hTV : Tendsto (fun n => totalVariationDistance (ν n) μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ X, (N X : ℝ≥0∞) ∂ν n) atTop (𝓝 (∫⁻ X, (N X : ℝ≥0∞) ∂μ)) := by
  have hEvent (j : ℕ) :
      Tendsto (fun n => ((ν n) {z | j < N z}).toReal) atTop (𝓝 ((μ {z | j < N z}).toReal)) := by
    have hSet : MeasurableSet {z | j < N z} := measurableSet_Ioi.preimage hN
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hTV ε hε] with n hn
    rw [Real.dist_eq]
    refine (event_le_totalVariationDistance (ν n) μ _ hSet).trans_lt ?_
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (totalVariationDistance_nonneg _ _)] using hn
  have hMean : Tendsto (fun n => ∫ X, (N X : ℝ) ∂ν n) atTop (𝓝 (∫ X, (N X : ℝ) ∂μ)) := by
    simp_rw [bounded_count_mean N hN K hBound]
    exact tendsto_finsetSum _ (fun j _ => hEvent j)
  have hLift (m : Measure S) [IsFiniteMeasure m] :
      ENNReal.ofReal (∫ X, (N X : ℝ) ∂m) = ∫⁻ X, (N X : ℝ≥0∞) ∂m := by
    rw [ofReal_integral_eq_lintegral_ofReal (bounded_count_integrable N hN K hBound m)
      (Eventually.of_forall fun _ => by positivity)]
    simp only [ENNReal.ofReal_natCast]
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hMean
  change Tendsto (fun n => ENNReal.ofReal (∫ X, (N X : ℝ) ∂ν n)) atTop
    (𝓝 (ENNReal.ofReal (∫ X, (N X : ℝ) ∂μ))) at h
  simpa only [hLift] using h

end WP.V5.Local.ConformalWitness.BadCapMultiplicity
