import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! A conditional lifetime kernel keeps its weak limit whenever the
remaining original child size is bounded below by a cofinal threshold. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace WP.V5.Brownian.BC

/-- Mix the original fixed-size probabilities by the distribution of the
retained child's actual size. -/
def retainedSizeMixture {X : Type*} [MeasurableSpace X]
    (sizes : ProbabilityMeasure ℕ) (paths : ℕ → ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨sizes.toMeasure.bind (fun m => (paths m).toMeasure),
    isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
      (Eventually.of_forall fun m => show IsProbabilityMeasure (paths m).toMeasure from inferInstance)⟩

/-- At any sequence of cofinal retained size laws, the entire mixture
of the original conditional path probabilities has the same weak limit. -/
theorem retainedSizeMixture_weak_limit {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (sizes : ℕ → ProbabilityMeasure ℕ)
    (paths : ℕ → ProbabilityMeasure X) (limit : ProbabilityMeasure X)
    (threshold : ℕ → ℕ) (hThreshold : Tendsto threshold atTop atTop)
    (hSizes : ∀ n, ∀ᵐ m ∂(sizes n).toMeasure, threshold n ≤ m)
    (hPaths : Tendsto paths atTop (𝓝 limit)) :
    Tendsto (fun n => retainedSizeMixture (sizes n) paths) atTop (𝓝 limit) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto] at hPaths ⊢
  intro f
  let integralAt (m : ℕ) := ∫⁻ x, (f x : ℝ≥0∞) ∂(paths m).toMeasure
  let q := ∫⁻ x, (f x : ℝ≥0∞) ∂limit.toMeasure
  have hTest : Measurable (fun x => (f x : ℝ≥0∞)) :=
    (ENNReal.continuous_coe.comp f.continuous).measurable
  have hIntegral (n : ℕ) :
      ∫⁻ x, (f x : ℝ≥0∞) ∂(retainedSizeMixture (sizes n) paths).toMeasure =
        ∫⁻ m, integralAt m ∂(sizes n).toMeasure := by
    exact Measure.lintegral_bind (measurable_of_countable _).aemeasurable hTest.aemeasurable
  have hWeak : Tendsto integralAt atTop (𝓝 q) := hPaths f
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨b,hab,hb⟩ := exists_between ha
    have hEvent : ∀ᶠ m in atTop, b < integralAt m := (tendsto_order.1 hWeak).1 b hb
    obtain ⟨M,hM⟩ := eventually_atTop.1 hEvent
    filter_upwards [tendsto_atTop.1 hThreshold M] with n hn
    rw [hIntegral n]
    calc
      a < b := hab
      _ = ∫⁻ _ : ℕ, b ∂(sizes n).toMeasure := by simp
      _ ≤ ∫⁻ m, integralAt m ∂(sizes n).toMeasure := by
        apply lintegral_mono_ae
        filter_upwards [hSizes n] with m hm
        exact (hM m (hn.trans hm)).le
  · intro a ha
    obtain ⟨b,hb,hba⟩ := exists_between ha
    have hEvent : ∀ᶠ m in atTop, integralAt m < b := (tendsto_order.1 hWeak).2 b hb
    obtain ⟨M,hM⟩ := eventually_atTop.1 hEvent
    filter_upwards [tendsto_atTop.1 hThreshold M] with n hn
    rw [hIntegral n]
    calc
      ∫⁻ m, integralAt m ∂(sizes n).toMeasure ≤ ∫⁻ _ : ℕ, b ∂(sizes n).toMeasure := by
        apply lintegral_mono_ae
        filter_upwards [hSizes n] with m hm
        exact (hM m (hn.trans hm)).le
      _ = b := by simp
      _ < a := hba

end WP.V5.Brownian.BC
