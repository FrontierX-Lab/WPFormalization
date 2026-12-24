import Papers.WP.Proof.Probability.PoissonIntegralBound

noncomputable section
namespace WP.Probability.PoissonIntegral
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
variable {E : Type*} [MeasurableSpace E]

/-- Signed finite-range approximations preserving the actual zero set. -/
def signedSimpleApprox (f : E → ℝ) (n : ℕ) : SimpleFunc E ℝ :=
  nonnegativeSimpleApprox (fun x => max (f x) 0) n -
    nonnegativeSimpleApprox (fun x => max (-f x) 0) n

theorem signedSimpleApprox_tendsto {f : E → ℝ} (hf : Measurable f) (x : E) :
    Tendsto (fun n => signedSimpleApprox f n x) atTop (𝓝 (f x)) := by
  have hp := nonnegativeSimpleApprox_tendsto _ (hf.max measurable_const)
    (fun _ => le_max_right _ _) x
  have hn := nonnegativeSimpleApprox_tendsto _ (hf.neg.max measurable_const)
    (fun _ => le_max_right _ _) x
  simpa only [signedSimpleApprox, SimpleFunc.coe_sub,
    Pi.sub_apply, Pi.neg_apply, max_zero_sub_max_neg_zero_eq_self] using hp.sub hn

theorem signedSimpleApprox_bound {f : E → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C) (n : ℕ) (x : E) :
    ‖signedSimpleApprox f n x‖ ≤ C := by
  have hp0 := nonnegativeSimpleApprox_nonneg (fun x => max (f x) 0) n x
  have hn0 := nonnegativeSimpleApprox_nonneg (fun x => max (-f x) 0) n x
  have hp := nonnegativeSimpleApprox_le _ (hf.max measurable_const)
    (fun _ => le_max_right _ _) n x
  have hn := nonnegativeSimpleApprox_le _ (hf.neg.max measurable_const)
    (fun _ => le_max_right _ _) n x
  simp only [Pi.neg_apply] at hn
  have hpC : max (f x) 0 ≤ C := max_le ((le_abs_self _).trans (hb x)) hC
  have hnC : max (-f x) 0 ≤ C := max_le ((neg_le_abs _).trans (hb x)) hC
  change |nonnegativeSimpleApprox (fun x => max (f x) 0) n x -
    nonnegativeSimpleApprox (fun x => max (-f x) 0) n x| ≤ C
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem signedSimpleApprox_support {f : E → ℝ} (hf : Measurable f) (n : ℕ) :
    Function.support (signedSimpleApprox f n : E → ℝ) ⊆ Function.support f := by
  intro x hx hzero
  apply hx
  have hp := nonnegativeSimpleApprox_le _ (hf.max measurable_const)
    (fun _ => le_max_right _ _) n x
  have hn := nonnegativeSimpleApprox_le _ (hf.neg.max measurable_const)
    (fun _ => le_max_right _ _) n x
  simp only [Pi.neg_apply] at hn
  rw [hzero] at hp hn
  simp only [max_self, neg_zero] at hp hn
  have hpz := le_antisymm hp (nonnegativeSimpleApprox_nonneg _ n x)
  have hnz := le_antisymm hn (nonnegativeSimpleApprox_nonneg _ n x)
  simp only [signedSimpleApprox, SimpleFunc.coe_sub, Pi.sub_apply, hpz, hnz, sub_self]

variable [TopologicalSpace E] [BorelSpace E] [T2Space E]

/-- Deterministic convergence of the actual integrals under every measure finite on compacts. -/
theorem signedSimpleApprox_integral_tendsto (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C)
    {K : Set E} (hK : IsCompact K) (hs : Function.support f ⊆ K) :
    Tendsto (fun n => ∫ x, signedSimpleApprox f n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hμ : μ K < ∞ := hK.measure_lt_top
  have hbound : Integrable (K.indicator (fun _ : E => C)) μ := by
    apply IntegrableOn.integrable_indicator
    · exact integrableOn_const hμ.ne
    · exact hK.measurableSet
  apply tendsto_integral_of_dominated_convergence (K.indicator (fun _ : E => C))
  · intro n
    exact (signedSimpleApprox f n).measurable.aestronglyMeasurable
  · exact hbound
  · intro n
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ K
    · simpa only [Set.indicator_of_mem hx] using signedSimpleApprox_bound hf hC hb n x
    · have hz : signedSimpleApprox f n x = 0 :=
        Function.notMem_support.mp (fun h => hx (hs (signedSimpleApprox_support hf n h)))
      simp [Set.indicator_of_notMem hx, hz]
  · exact Eventually.of_forall (signedSimpleApprox_tendsto hf)

/-- The squares converge under the same genuine compact support bound. -/
theorem signedSimpleApprox_sq_integral_tendsto (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C)
    {K : Set E} (hK : IsCompact K) (hs : Function.support f ⊆ K) :
    Tendsto (fun n => ∫ x, (signedSimpleApprox f n x)^2 ∂μ) atTop
      (𝓝 (∫ x, (f x)^2 ∂μ)) := by
  have hbound : Integrable (K.indicator (fun _ : E => C^2)) μ :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  apply tendsto_integral_of_dominated_convergence (K.indicator (fun _ : E => C^2))
  · intro n
    exact ((signedSimpleApprox f n).measurable.pow_const 2).aestronglyMeasurable
  · exact hbound
  · intro n
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (signedSimpleApprox_bound hf hC hb n x) 2
    · have hz : signedSimpleApprox f n x = 0 :=
        Function.notMem_support.mp (fun h => hx (hs (signedSimpleApprox_support hf n h)))
      simp [Set.indicator_of_notMem hx, hz]
  · exact Eventually.of_forall (fun x => (signedSimpleApprox_tendsto hf x).pow 2)

end WP.Probability.PoissonIntegral
