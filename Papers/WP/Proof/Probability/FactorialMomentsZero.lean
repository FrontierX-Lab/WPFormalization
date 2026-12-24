import Papers.WP.Proof.Probability.FinitePoissonSums
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Reduction of the nonnegative-rate factorial moment criterion to its
strictly-positive-rate case. Zero coordinates are removed by induction, using
their first factorial moment and Markov's inequality. -/

noncomputable section
universe v
namespace WP.Probability
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

lemma MixedFactorialMomentLimit.firstMoment {d : ℕ} {Ω : ℕ → Type v}
    [∀ n, MeasurableSpace (Ω n)] {μ : (n : ℕ) → Measure (Ω n)}
    {X : (n : ℕ) → Ω n → Fin d → ℕ} {rates : Fin d → ℝ≥0}
    (hmom : MixedFactorialMomentLimit μ X rates) (i : Fin d) :
    Tendsto (fun n => ∫⁻ ω, (X n ω i : ℝ≥0∞) ∂μ n) atTop
      (𝓝 (rates i : ℝ≥0∞)) := by
  classical
  simpa [Pi.single_apply, apply_ite, Finset.prod_ite_eq', Nat.descFactorial_one] using
    hmom (Pi.single i 1)

lemma MixedFactorialMomentLimit.removeCoordinate {d : ℕ} {Ω : ℕ → Type v}
    [∀ n, MeasurableSpace (Ω n)] {μ : (n : ℕ) → Measure (Ω n)}
    {X : (n : ℕ) → Ω n → Fin (d + 1) → ℕ} {rates : Fin (d + 1) → ℝ≥0}
    (hmom : MixedFactorialMomentLimit μ X rates) (i : Fin (d + 1)) :
    MixedFactorialMomentLimit μ (fun n ω j => X n ω (i.succAbove j))
      (fun j => rates (i.succAbove j)) := by
  intro α
  have h := hmom (i.insertNth 0 α)
  simpa only [Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, Nat.descFactorial_zero, Nat.cast_one,
    pow_zero, one_mul] using h

lemma productPoissonMeasure_insert_zero {d : ℕ} (rates : Fin (d + 1) → ℝ≥0)
    (i : Fin (d + 1)) (hi : rates i = 0) :
    (productPoissonMeasure (fun j => rates (i.succAbove j))).map (i.insertNth 0) =
      productPoissonMeasure rates := by
  have h := (measurePreserving_piFinSuccAbove (fun j => poissonMeasure (rates j)) i).symm.map_eq
  rw [hi, poissonMeasure_zero_eq_dirac, Measure.dirac_prod,
    Measure.map_map (MeasurableEquiv.piFinSuccAbove (fun _ => ℕ) i).symm.measurable
      measurable_prodMk_left] at h
  exact h

/-- A zero limiting rate forces the corresponding coordinate to vanish in
probability. This uses only the unit multi-index already present in the
mixed-moment hypothesis; no separate integrability hypothesis is required. -/
lemma MixedFactorialMomentLimit.zeroCoordinate {d : ℕ} {Ω : ℕ → Type v}
    [∀ n, MeasurableSpace (Ω n)] {μ : (n : ℕ) → Measure (Ω n)}
    {X : (n : ℕ) → Ω n → Fin d → ℕ} {rates : Fin d → ℝ≥0}
    (hmom : MixedFactorialMomentLimit μ X rates)
    (hX : ∀ᶠ n in atTop, AEMeasurable (X n) (μ n))
    (i : Fin d) (hi : rates i = 0) :
    Tendsto (fun n => μ n {ω | X n ω i ≠ 0}) atTop (𝓝 0) := by
  have hm : Tendsto (fun n => ∫⁻ ω, (X n ω i : ℝ≥0∞) ∂μ n) atTop (𝓝 0) := by
    simpa [hi] using hmom.firstMoment i
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hX] with n hx
  apply meas_le_lintegral₀
    ((measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp_aemeasurable
      ((measurable_pi_apply i).comp_aemeasurable hx))
  intro ω hω
  change (1 : ℝ≥0∞) ≤ (X n ω i : ℝ≥0∞)
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hω

/-- Reinsert a zero coordinate after proving convergence for the remaining
coordinates. A measurable envelope of the exceptional event preserves the
original almost-everywhere measurability assumptions. -/
theorem lawConverges_poisson_of_remove_zero {d : ℕ} {Ω : ℕ → Type v}
    [∀ n, MeasurableSpace (Ω n)] (μ : (n : ℕ) → Measure (Ω n))
    (X : (n : ℕ) → Ω n → Fin (d + 1) → ℕ)
    (hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    (hX : ∀ᶠ n in atTop, AEMeasurable (X n) (μ n))
    (rates : Fin (d + 1) → ℝ≥0) (hmom : MixedFactorialMomentLimit μ X rates)
    (i : Fin (d + 1)) (hi : rates i = 0)
    (hLaw : LawConverges μ (fun n ω j => X n ω (i.succAbove j))
      (productPoissonMeasure (fun j => rates (i.succAbove j))) id) :
    LawConverges μ X (productPoissonMeasure rates) id := by
  let Y : (n : ℕ) → Ω n → Fin (d + 1) → ℕ :=
    fun n ω => i.insertNth 0 (fun j => X n ω (i.succAbove j))
  have hc : Continuous (fun z : Fin d → ℕ => (i.insertNth 0 z : Fin (d + 1) → ℕ)) :=
    continuous_const.finInsertNth i continuous_id
  have hp : Measurable (fun z : Fin (d + 1) → ℕ => fun j => z (i.succAbove j)) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply _
  have hY : ∀ᶠ n in atTop, AEMeasurable (Y n) (μ n) := by
    filter_upwards [hX] with n hx
    exact hc.measurable.comp_aemeasurable (hp.comp_aemeasurable hx)
  have hLawY : LawConverges μ Y (productPoissonMeasure rates) id := by
    intro f
    have h := lawConverges_continuous_map μ _ _ id hLaw _ hc f
    simp only [id_eq]
    rw [← productPoissonMeasure_insert_zero rates i hi,
      integral_map hc.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    exact h
  let A : (n : ℕ) → Set (Ω n) := fun n => toMeasurable (μ n) {ω | X n ω i ≠ 0}
  apply lawConverges_of_eq_off_bad_events μ X Y _ id hprob hX hY A
    (Eventually.of_forall fun n => measurableSet_toMeasurable _ _) _ _ hLawY
  · apply Eventually.of_forall
    intro n ω hω
    have hz : X n ω i = 0 := by
      by_contra hn
      exact hω (subset_toMeasurable (μ n) _ hn)
    symm
    apply Fin.insertNth_eq_iff.mpr
    exact ⟨hz.symm, funext fun _ => rfl⟩
  · have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hmom.zeroCoordinate hX i hi)
    simpa [A, measureReal_def, Function.comp_def] using ht

/-- The full nonnegative-rate criterion follows from the positive-rate
criterion on every finite dimension, including dimension zero. The argument
is purely a reduction: it does not prove the positive-rate criterion. -/
theorem factorial_moments_poisson_nonneg_of_positive
    (positive : ∀ {d : ℕ} {Ω : ℕ → Type v} [∀ n, MeasurableSpace (Ω n)]
      (μ : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → Fin d → ℕ),
      (∀ᶠ n in atTop, IsProbabilityMeasure (μ n)) →
      (∀ᶠ n in atTop, AEMeasurable (X n) (μ n)) →
      ∀ rates : Fin d → ℝ≥0, (∀ i, 0 < rates i) →
      MixedFactorialMomentLimit μ X rates →
      LawConverges μ X (productPoissonMeasure rates) id)
    {d : ℕ} {Ω : ℕ → Type v} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → Fin d → ℕ)
    (hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    (hX : ∀ᶠ n in atTop, AEMeasurable (X n) (μ n))
    (rates : Fin d → ℝ≥0) (hmom : MixedFactorialMomentLimit μ X rates) :
    LawConverges μ X (productPoissonMeasure rates) id := by
  induction d with
  | zero => exact positive μ X hprob hX rates (fun i => Fin.elim0 i) hmom
  | succ d ih =>
    by_cases hp : ∀ i, 0 < rates i
    · exact positive μ X hprob hX rates hp hmom
    · obtain ⟨i, hi⟩ := not_forall.mp hp
      have hz : rates i = 0 := le_antisymm (not_lt.mp hi) zero_le
      have hX' : ∀ᶠ n in atTop,
          AEMeasurable (fun ω j => X n ω (i.succAbove j)) (μ n) := by
        filter_upwards [hX] with n hx
        exact (measurable_pi_iff.mpr fun j => measurable_pi_apply _).comp_aemeasurable hx
      exact lawConverges_poisson_of_remove_zero μ X hprob hX rates hmom i hz
        (ih _ hX' _ (hmom.removeCoordinate i))

end WP.Probability
