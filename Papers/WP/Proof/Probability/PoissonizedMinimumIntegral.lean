import Papers.WP.Proof.Probability.FiniteSampleMinimumIntegral
import Papers.WP.Proof.Probability.PoissonGeneratingFunction

noncomputable section
namespace WP.Probability
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical

variable {E : Type*} [MeasurableSpace E]

theorem measurable_timeSurvival (P : Measure E) [SFinite P]
    {τ : E → ℝ≥0} (hτ : Measurable τ) :
    Measurable (fun p => P {q | τ p < τ q}) := by
  exact measurable_measure_prodMk_left
    (measurableSet_lt (hτ.comp measurable_fst) (hτ.comp measurable_snd))

/-- The Poisson mixture of strict-minimum weights. This identity requires no
diffuseness: configurations with tied minima contribute zero on the left. -/
theorem poissonized_minimum_integral (P : Measure E) [IsProbabilityMeasure P]
    {τ : E → ℝ≥0} {f : E → ℝ≥0∞} (hτ : Measurable τ) (hf : Measurable f)
    (r : ℝ≥0) :
    (∑' n : ℕ, poissonMeasure r {n} *
      ∫⁻ x, ∑ i : Fin n, sampleMinimumWeight τ f i x
        ∂Measure.pi (fun _ : Fin n => P)) =
      ∫⁻ p, f p * (r : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-(r : ℝ) * (P {q | τ q ≤ τ p}).toReal)) ∂P := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, lintegral_zero, mul_zero, zero_add]
  simp_rw [lintegral_sum_sampleMinimumWeight P hτ hf]
  have hm := measurable_timeSurvival P hτ
  have hswap (n : ℕ) : poissonMeasure r {n + 1} *
      ((n + 1 : ℕ) * ∫⁻ p, f p * P {q | τ p < τ q} ^ n ∂P) =
      ∫⁻ p, f p * ((n + 1 : ℕ) * poissonMeasure r {n + 1} * P {q | τ p < τ q} ^ n) ∂P := by
    rw [← lintegral_const_mul' ((n + 1 : ℕ) : ℝ≥0∞)
      (fun p => f p * P {q | τ p < τ q} ^ n) (by simp),
      ← lintegral_const_mul' (poissonMeasure r {n + 1})
        (fun p => ((n + 1 : ℕ) : ℝ≥0∞) * (f p * P {q | τ p < τ q} ^ n))
        (measure_ne_top _ _)]
    apply lintegral_congr
    intro p
    ring
  simp_rw [hswap]
  rw [← lintegral_tsum (f := fun n p =>
    f p * (((n + 1 : ℕ) : ℝ≥0∞) * poissonMeasure r {n + 1} * P {q | τ p < τ q} ^ n))
    (fun n => (show Measurable (fun p =>
      f p * (((n + 1 : ℕ) : ℝ≥0∞) * poissonMeasure r {n + 1} * P {q | τ p < τ q} ^ n)) from
        hf.mul (measurable_const.mul (hm.pow_const n))).aemeasurable)]
  apply lintegral_congr
  intro p
  rw [ENNReal.tsum_mul_left]
  have hcoe : ((P {q | τ p < τ q}).toNNReal : ℝ≥0∞) = P {q | τ p < τ q} :=
    ENNReal.coe_toNNReal (measure_ne_top _ _)
  rw [← hcoe, poissonMeasure_sizeBias_generatingFunction, ← mul_assoc]
  congr 2
  have hsets : {q | τ q ≤ τ p}ᶜ = {q | τ p < τ q} := by ext q; simp
  have hsum : P {q | τ q ≤ τ p} + P {q | τ p < τ q} = 1 := by
    rw [← hsets, measure_add_measure_compl (measurableSet_le hτ measurable_const), measure_univ]
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hreal
  simp only [ENNReal.coe_toNNReal_eq_toReal]
  congr 1
  have hsur : (P {q | τ p < τ q}).toReal - 1 = -(P {q | τ q ≤ τ p}).toReal := by linarith
  rw [hsur]
  ring

end WP.Probability
