import Papers.WP.Proof.Probability.FinitePoissonPointMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

noncomputable section
namespace WP.Probability
open MeasureTheory Set
open scoped ENNReal NNReal Classical

variable {E : Type*} [MeasurableSpace E]

def sampleMinimumWeight {n : ℕ} (τ : E → ℝ≥0) (f : E → ℝ≥0∞)
    (i : Fin n) (x : Fin n → E) : ℝ≥0∞ :=
  if ∀ j, j ≠ i → τ (x i) < τ (x j) then f (x i) else 0

theorem measurable_sampleMinimumWeight {n : ℕ} {τ : E → ℝ≥0} {f : E → ℝ≥0∞}
    (hτ : Measurable τ) (hf : Measurable f) (i : Fin n) :
    Measurable (sampleMinimumWeight τ f i) := by
  apply Measurable.ite _ (hf.comp (measurable_pi_apply i)) measurable_const
  simpa only [ofPred_forall, Function.comp_def] using MeasurableSet.iInter fun j =>
    MeasurableSet.imp (show MeasurableSet {x : Fin n → E | j ≠ i} by
      by_cases h : j ≠ i <;> simp [h])
      (measurableSet_lt (hτ.comp (measurable_pi_apply i))
        (hτ.comp (measurable_pi_apply j)))

omit [MeasurableSpace E] in
theorem sampleMinimumWeight_insertNth {n : ℕ} (τ : E → ℝ≥0) (f : E → ℝ≥0∞)
    (i : Fin (n + 1)) (p : E) (x : Fin n → E) :
    sampleMinimumWeight τ f i (i.insertNth p x) =
      if ∀ j, τ p < τ (x j) then f p else 0 := by
  unfold sampleMinimumWeight
  simp only [i.forall_iff_succAbove, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, ne_eq, not_true_eq_false, false_implies, true_and,
    Fin.succAbove_ne, not_false_eq_true, forall_const]

/-- One specified coordinate contributes the minimum with the exact iid
survival power. This formula includes ties by using strict inequalities. -/
theorem lintegral_sampleMinimumWeight (P : Measure E) [IsProbabilityMeasure P]
    {τ : E → ℝ≥0} {f : E → ℝ≥0∞} (hτ : Measurable τ) (hf : Measurable f)
    (n : ℕ) (i : Fin (n + 1)) :
    (∫⁻ x, sampleMinimumWeight τ f i x ∂Measure.pi (fun _ : Fin (n + 1) => P)) =
      ∫⁻ p, f p * (P {q | τ p < τ q}) ^ n ∂P := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) i
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => P) i).symm
  rw [← he.lintegral_comp (measurable_sampleMinimumWeight hτ hf i)]
  change (∫⁻ y : E × (Fin n → E), sampleMinimumWeight τ f i (e.symm y)
    ∂P.prod (Measure.pi (fun _ : Fin n => P))) = _
  have hpoint (y : E × (Fin n → E)) :
      sampleMinimumWeight τ f i (e.symm y) =
        if ∀ j, τ y.1 < τ (y.2 j) then f y.1 else 0 :=
    sampleMinimumWeight_insertNth τ f i y.1 y.2
  simp_rw [hpoint]
  rw [lintegral_prod _]
  · apply lintegral_congr
    intro p
    let A : Set (Fin n → E) := {x | ∀ j, τ p < τ (x j)}
    have hA : MeasurableSet A := by
      simpa only [A, ofPred_forall, Function.comp_def] using MeasurableSet.iInter fun j =>
        measurableSet_lt measurable_const (hτ.comp (measurable_pi_apply j))
    change (∫⁻ x, if x ∈ A then f p else 0 ∂Measure.pi (fun _ : Fin n => P)) = _
    have hI := lintegral_indicator_const (μ := Measure.pi (fun _ : Fin n => P)) hA (f p)
    simp only [Set.indicator_apply] at hI
    rw [hI]
    have hset : A = Set.univ.pi (fun _ : Fin n => {q | τ p < τ q}) := by ext x; simp [A]
    rw [hset, Measure.pi_pi]
    simp
  · apply Measurable.aemeasurable
    apply Measurable.ite _ (hf.comp measurable_fst) measurable_const
    simpa only [ofPred_forall, Function.comp_def] using MeasurableSet.iInter fun j =>
      measurableSet_lt (hτ.comp measurable_fst)
        (hτ.comp ((measurable_pi_apply j).comp measurable_snd))

theorem lintegral_sum_sampleMinimumWeight (P : Measure E) [IsProbabilityMeasure P]
    {τ : E → ℝ≥0} {f : E → ℝ≥0∞} (hτ : Measurable τ) (hf : Measurable f)
    (n : ℕ) :
    (∫⁻ x, ∑ i : Fin (n + 1), sampleMinimumWeight τ f i x
      ∂Measure.pi (fun _ : Fin (n + 1) => P)) =
      (n + 1 : ℕ) * ∫⁻ p, f p * (P {q | τ p < τ q}) ^ n ∂P := by
  rw [lintegral_finsetSum _ (fun i _ => measurable_sampleMinimumWeight hτ hf i)]
  simp only [lintegral_sampleMinimumWeight P hτ hf n, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

end WP.Probability
