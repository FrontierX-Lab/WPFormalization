import Papers.WP.Proof.Probability.PoissonLaplaceApprox
import Papers.WP.Proof.Probability.MarkedPoissonPrefix

noncomputable section
namespace WP.Probability.PoissonIntegral
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]

/-- A signed bounded measurable function with an actual compact support bound is integrable. -/
theorem bounded_supported_integrable (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C)
    {K : Set E} (hK : IsCompact K) (hs : Function.support f ⊆ K) : Integrable f μ := by
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  exact Measure.integrableOn_of_bounded hK.measure_lt_top.ne hf.aestronglyMeasurable
    (Eventually.of_forall hb)

/-- Deterministic domination by the mass of the actual support window. -/
theorem integral_norm_le_window_mass (μ : Measure E) {f : E → ℝ} {C : ℝ}
    (hb : ∀ x, ‖f x‖ ≤ C) (W : RelCompactBorelWindow E)
    (hW : μ W.carrier < ∞) (hs : Function.support f ⊆ W.carrier) :
    ‖∫ x, f x ∂μ‖ ≤ C * (μ W.carrier).toReal := by
  have he : (∫ x in W.carrier, f x ∂μ) = ∫ x, f x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      Function.notMem_support.mp (fun h => hx (hs h))
  rw [← he]
  exact norm_setIntegral_le_of_norm_le_const hW (fun x _ => hb x)

/-- Every actual counting-measure integral is dominated pointwise by the genuine window count. -/
theorem pointMeasure_integral_norm_le_count {f : E → ℝ} {C : ℝ}
    (hb : ∀ x, ‖f x‖ ≤ C) (W : RelCompactBorelWindow E)
    (hs : Function.support f ⊆ W.carrier) (ξ : PointMeasure E) :
    ‖∫ x, f x ∂ξ.toMeasure‖ ≤ C * (ξ.count E W : ℝ) := by
  have h := integral_norm_le_window_mass ξ.toMeasure hb W
    (window_measure_lt_top E ξ.toMeasure W) hs
  simpa only [PointMeasure.count_spec, ENNReal.toReal_natCast] using h

/-- The original half-line support bound gives a genuine compact set. -/
theorem nnreal_prefix_isCompact (R : ℝ≥0) : IsCompact (Iic R) := by
  simpa only [nnrealPrefixWindow, closure_Iic] using (nnrealPrefixWindow R).compactClosure

end WP.Probability.PoissonIntegral
