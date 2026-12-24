import Papers.WP.Proof.RandomGeometry.V5BCNative.RawRootDecorationTV.ShiftedPrefix

/-! The actual q-complete-root mass M is finite by its literal carrier.
Integrate the genuine residual-child prefix error against its SAME actual
limiting complete law. No tail moment, independence, monotone depth or
conditional-law conclusion is introduced as a new premise. -/
noncomputable section
namespace WP.V5.Brownian.BC.RawRootDecorationTV
open Common VertexRoot StarFactor MeasurePrefixTV NativeLawClosure MeasureTheory Filter
open scoped Topology

/-- Exact actual remaining nonroot size is n-completeSideMass. If it is
nonpositive, the cost is one. Continuous angles/area marks and all finite
other children remain in the integrating measure. -/
def residualPrefixError (h : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∫ d, residualPrefixCost halfType h n (completeSideMass d) ∂infiniteCompleteDecorationLaw

lemma measurable_residualPrefixCost (θ : SpineType) (h : ℕ → ℕ) (n : ℕ) :
    Measurable (fun d : CompleteDecoration => residualPrefixCost θ h n (completeSideMass d)) :=
  (measurable_of_countable (fun M => residualPrefixCost θ h n M)).comp
    measurable_completeSideMass

/-- Current-paper OWN actual-child consumption: arbitrary deterministic
h_n=o(sqrt n), including zero/nonmonotone depths, has vanishing mean genuine
residual-child prefix TV. No desired forest/common-source law is a field. -/
theorem actual_residual_prefix_error_tendsto (h : ℕ → ℕ)
    (hh : Tendsto (fun n => (h n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (residualPrefixError h) atTop (𝓝 0) := by
  let := native_infiniteCompleteDecorationLaw_probability
  have hd := tendsto_integral_of_dominated_convergence
    (μ := infiniteCompleteDecorationLaw) (fun _ : CompleteDecoration => (1 : ℝ))
    (fun n => (measurable_residualPrefixCost halfType h n).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun n => Eventually.of_forall (fun d => by
      rw [Real.norm_eq_abs, abs_of_nonneg (residualPrefixCost_unit_bounds halfType h n _).1]
      exact (residualPrefixCost_unit_bounds halfType h n _).2))
    (Eventually.of_forall (fun d =>
      actual_fixed_mass_residual_prefix_cost_tendsto halfType h hh (completeSideMass d)))
  change Tendsto (fun n => ∫ d, residualPrefixCost halfType h n (completeSideMass d)
    ∂infiniteCompleteDecorationLaw) atTop (𝓝 0)
  simpa only [integral_zero] using hd

end WP.V5.Brownian.BC.RawRootDecorationTV
