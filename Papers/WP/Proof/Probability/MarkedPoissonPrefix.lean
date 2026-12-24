import Papers.WP.Proof.Probability.MarkedFirstPointDefinitions
import Papers.WP.Proof.Probability.CompactVaguePairingMeasurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Finite whole-mark time prefixes of the actual marked PPP

First moments are derived from the genuine finite-window Poisson count laws
and extended to Borel sets by compact exhaustion. Finite mark intensity then
gives almost-sure finiteness of every bounded time prefix, without diffuseness,
strict positivity, or infinite total time intensity.
-/

noncomputable section

namespace WP.Probability

open MeasureTheory ProbabilityTheory Set Filter
open scoped _root_.Topology ENNReal NNReal

/-- The nonnegative first moment of the actual Poisson measure, including zero rate. -/
theorem lintegral_natCast_poissonMeasure (r : ℝ≥0) :
    (∫⁻ n : ℕ, (n : ℝ≥0∞) ∂poissonMeasure r) = r := by
  have hrec (n : ℕ) :
      ((n + 1 : ℕ) : ℝ≥0∞) * poissonMeasure r {n + 1} =
        (r : ℝ≥0∞) * poissonMeasure r {n} := by
    rw [poissonMeasure_singleton, poissonMeasure_singleton]
    have hr : ((n + 1 : ℕ) : ℝ) *
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) =
        (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) := by
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have h := congrArg ENNReal.ofReal hr
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ)),
      ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_natCast,
      ENNReal.ofReal_coe_nnreal] at h
    exact h
  rw [lintegral_countable', tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  simp_rw [hrec]
  rw [ENNReal.tsum_mul_left]
  have hsum : (∑' n : ℕ, poissonMeasure r {n}) = 1 := by
    have h := lintegral_countable' (μ := poissonMeasure r) (fun _ : ℕ => (1 : ℝ≥0∞))
    simpa using h.symm
  rw [hsum, mul_one]

/-- A single genuine relatively compact window count has its specified Poisson law. -/
theorem poisson_pointMeasure_window_count_hasLaw
    (E : Type*) [TopologicalSpace E] [MeasurableSpace E]
    (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E ν Q)
    (W : RelCompactBorelWindow E) :
    HasLaw (fun ξ : PointMeasure E => ξ.count E W)
      (poissonMeasure (ν W.carrier).toNNReal) Q := by
  let B : Fin 1 → RelCompactBorelWindow E := fun _ => W
  have hd : DisjointWindows E B := by
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  let r : Fin 1 → ℝ≥0 := windowRates E ν B
  have he : HasLaw (fun z : Fin 1 → ℕ => z 0) (poissonMeasure (r 0))
      (productPoissonMeasure r) :=
    (measurePreserving_eval (fun i => poissonMeasure (r i)) (0 : Fin 1)).hasLaw
  simpa only [Function.comp_def, windowCountVector, windowRates, B, r] using
    he.fun_comp (hQ 1 B hd)

/-- The Campbell first-moment formula on a genuine relatively compact window. -/
theorem poisson_pointMeasure_lintegral_window
    (E : Type*) [TopologicalSpace E] [MeasurableSpace E]
    (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E ν Q)
    (W : RelCompactBorelWindow E) :
    (∫⁻ ξ : PointMeasure E, ξ.toMeasure W.carrier ∂(Q : Measure (PointMeasure E))) =
      ν W.carrier := by
  simp_rw [PointMeasure.count_spec]
  rw [(poisson_pointMeasure_window_count_hasLaw E ν Q hQ W).lintegral_comp
    (Measurable.of_discrete.aemeasurable :
      AEMeasurable (fun n : ℕ => (n : ℝ≥0∞)) (poissonMeasure (ν W.carrier).toNNReal))]
  rw [lintegral_natCast_poissonMeasure]
  exact ENNReal.coe_toNNReal (window_measure_lt_top E ν W).ne

/-- The Campbell first-moment formula for every Borel set, allowing infinite
intensity and noncompact sets. It concerns the actual random counting measure. -/
theorem poisson_pointMeasure_lintegral_eval
    (E : Type*) [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E ν Q)
    (A : Set E) (hA : MeasurableSet A) :
    (∫⁻ ξ : PointMeasure E, ξ.toMeasure A ∂(Q : Measure (PointMeasure E))) = ν A := by
  let W : ℕ → RelCompactBorelWindow E := fun n =>
    ⟨A ∩ compactCovering E n,
      hA.inter (isCompact_compactCovering E n).measurableSet,
      (isCompact_compactCovering E n).of_isClosed_subset isClosed_closure
        (closure_minimal inter_subset_right (isCompact_compactCovering E n).isClosed)⟩
  have hmono : Monotone (fun n => (W n).carrier) :=
    fun i j hij => inter_subset_inter_right A (compactCovering_subset E hij)
  have hcover : (⋃ n, (W n).carrier) = A := by
    dsimp only [W]
    rw [← inter_iUnion, iUnion_compactCovering, inter_univ]
  have he (m : Measure E) : m A = ⨆ n, m (W n).carrier := by
    rw [← hcover]
    exact Monotone.measure_iUnion hmono
  calc
    (∫⁻ ξ : PointMeasure E, ξ.toMeasure A ∂(Q : Measure (PointMeasure E))) =
        ∫⁻ ξ : PointMeasure E, ⨆ n, ξ.toMeasure (W n).carrier ∂(Q : Measure (PointMeasure E)) := by
      apply lintegral_congr
      intro ξ
      exact he ξ.toMeasure
    _ = ⨆ n, ∫⁻ ξ : PointMeasure E, ξ.toMeasure (W n).carrier ∂(Q : Measure (PointMeasure E)) := by
      apply lintegral_iSup
      · intro n
        exact pointMeasure_borel_eval_measurable (W n).measurableSet
      · intro i j hij ξ
        exact measure_mono (hmono hij)
    _ = ⨆ n, ν (W n).carrier := by
      congr 1
      funext n
      exact poisson_pointMeasure_lintegral_window E ν Q hQ (W n)
    _ = ν A := (he ν).symm

/-- A Borel set of finite intensity contains finitely many actual PPP points
almost surely, even when that set is not relatively compact. -/
theorem poisson_pointMeasure_finite_borel_ae
    (E : Type*) [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E ν Q)
    (A : Set E) (hA : MeasurableSet A) (hν : ν A < ∞) :
    ∀ᵐ ξ ∂(Q : Measure (PointMeasure E)), ξ.toMeasure A < ∞ := by
  apply ae_lt_top (pointMeasure_borel_eval_measurable hA)
  rw [poisson_pointMeasure_lintegral_eval E ν Q hQ A hA]
  exact hν.ne

/-- A bounded time prefix contains finitely many points across all marks
almost surely. No diffuseness or positive-total-intensity assumption is used. -/
theorem markedPoisson_timePrefix_ae_lt_top
    (ν : Measure ℝ≥0) [IsLocallyFiniteMeasure ν]
    (η : Measure ℕ) [IsFiniteMeasure η]
    (Q : ProbabilityMeasure (PointMeasure MarkedLengthSpace))
    (hQ : IsPoissonPointProcessLaw MarkedLengthSpace (ν.prod η) Q) (T : ℝ≥0) :
    ∀ᵐ ξ ∂(Q : Measure (PointMeasure MarkedLengthSpace)),
      ξ.toMeasure (Iic T ×ˢ (univ : Set ℕ)) < ∞ := by
  apply poisson_pointMeasure_finite_borel_ae MarkedLengthSpace (ν.prod η) Q hQ
    (Iic T ×ˢ (univ : Set ℕ)) (measurableSet_Iic.prod MeasurableSet.univ)
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top
    (window_measure_lt_top ℝ≥0 ν (nnrealPrefixWindow T)) (measure_lt_top η univ)

/-- One almost-sure event controls every real time prefix, by coordinating
the countably many natural-number prefixes and then using monotonicity. -/
theorem markedPoisson_timePrefixFinite_ae
    (ν : Measure ℝ≥0) [IsLocallyFiniteMeasure ν]
    (η : Measure ℕ) [IsFiniteMeasure η]
    (Q : ProbabilityMeasure (PointMeasure MarkedLengthSpace))
    (hQ : IsPoissonPointProcessLaw MarkedLengthSpace (ν.prod η) Q) :
    ∀ᵐ ξ ∂(Q : Measure (PointMeasure MarkedLengthSpace)), MarkedTimePrefixFinite ξ := by
  have hnat (n : ℕ) := markedPoisson_timePrefix_ae_lt_top ν η Q hQ (n : ℝ≥0)
  filter_upwards [ae_all_iff.mpr hnat] with ξ hξ
  intro T
  obtain ⟨n, hn⟩ := exists_nat_ge T
  exact (measure_mono (Set.prod_mono (Iic_subset_Iic.mpr hn) (Subset.refl _))).trans_lt (hξ n)

end WP.Probability
