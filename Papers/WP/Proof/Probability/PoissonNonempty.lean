import Papers.WP.Proof.Probability.MarkedPoissonPrefix
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
namespace WP.Probability
open MeasureTheory ProbabilityTheory Set Filter
open scoped _root_.Topology ENNReal NNReal

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]

/-- Infinite total intensity makes the actual Poisson counting measure nonempty
almost surely; no first-moment assumption on the process is needed. -/
theorem poisson_pointMeasure_nonzero_ae
    (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E ν Q)
    (hν : ν univ = ∞) :
    ∀ᵐ ξ ∂(Q : Measure (PointMeasure E)), ξ.toMeasure ≠ 0 := by
  let W : ℕ → RelCompactBorelWindow E := fun n =>
    ⟨compactCovering E n, (isCompact_compactCovering E n).measurableSet,
      by rw [(isCompact_compactCovering E n).isClosed.closure_eq]
         exact isCompact_compactCovering E n⟩
  have hlim : Tendsto (fun n => ν (W n).carrier) atTop (𝓝 ∞) := by
    simpa only [W, iUnion_compactCovering, hν, Function.comp_def] using
      tendsto_measure_iUnion_atTop (μ := ν) (compactCovering_subset E)
  have hreal : Tendsto (fun n => (ν (W n).carrier).toReal) atTop atTop := by
    apply ENNReal.tendsto_ofReal_nhds_top.mp
    simpa only [ENNReal.ofReal_toReal (window_measure_lt_top E ν _).ne] using hlim
  have hexp : Tendsto
      (fun n => ENNReal.ofReal (Real.exp (-(ν (W n).carrier).toReal))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp hreal)
  have hbound (n : ℕ) :
      (Q : Measure (PointMeasure E)) {ξ | ξ.toMeasure = 0} ≤
        ENNReal.ofReal (Real.exp (-(ν (W n).carrier).toReal)) := by
    have he := (poisson_pointMeasure_window_count_hasLaw E ν Q hQ (W n)).measure_eq
      (p := fun n : ℕ => n = 0) (measurableSet_singleton (0 : ℕ))
    change (Q : Measure (PointMeasure E)) {ξ | ξ.count E (W n) = 0} =
      poissonMeasure (ν (W n).carrier).toNNReal {0} at he
    have hvoid : (Q : Measure (PointMeasure E)) {ξ | ξ.count E (W n) = 0} =
        ENNReal.ofReal (Real.exp (-(ν (W n).carrier).toReal)) := by
      simpa only [Set.mem_singleton_iff, poissonMeasure_singleton, pow_zero, Nat.factorial_zero,
        Nat.cast_one, mul_one, div_one, ENNReal.coe_toNNReal_eq_toReal] using he
    rw [← hvoid]
    apply measure_mono
    intro ξ hξ
    apply Nat.cast_injective (R := ℝ≥0∞)
    rw [Nat.cast_zero, ← PointMeasure.count_spec, hξ]
    simp
  have hz : (Q : Measure (PointMeasure E)) {ξ | ξ.toMeasure = 0} = 0 :=
    le_antisymm (ge_of_tendsto hexp (Eventually.of_forall hbound)) bot_le
  simpa only [ae_iff, not_not] using hz

/-- Under the original positive-mark and infinite-time assumptions, the marked
PPP has some actual atom almost surely. -/
theorem markedPoisson_nonzero_ae
    (ν : Measure ℝ≥0) [IsLocallyFiniteMeasure ν]
    (η : Measure ℕ) [IsFiniteMeasure η]
    (hν : ν univ = ∞) (hη : η univ ≠ 0)
    (Q : ProbabilityMeasure (PointMeasure MarkedLengthSpace))
    (hQ : IsPoissonPointProcessLaw MarkedLengthSpace (ν.prod η) Q) :
    ∀ᵐ ξ ∂(Q : Measure (PointMeasure MarkedLengthSpace)), ξ.toMeasure ≠ 0 := by
  apply poisson_pointMeasure_nonzero_ae (ν.prod η) Q hQ
  rw [← univ_prod_univ, Measure.prod_prod, hν]
  exact ENNReal.top_mul hη

end WP.Probability
