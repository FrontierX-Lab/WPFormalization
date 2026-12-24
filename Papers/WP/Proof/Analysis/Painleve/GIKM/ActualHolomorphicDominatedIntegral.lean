import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Dominated holomorphic integrals, with derivative bounds proved by Cauchy's formula. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis
open Complex Set Filter Metric MeasureTheory
open scoped Topology

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Parameter measurability of the complex derivative follows from measurable difference
quotients. It is not an extra derivative-measurability assumption. -/
theorem aestronglyMeasurable_complex_deriv_parameter
    {F : ℂ → α → E} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ z, AEStronglyMeasurable (F z) μ)
    (hhol : ∀ᵐ a ∂μ, DifferentiableOn ℂ (fun z => F z a) U)
    {z : ℂ} (hz : z ∈ U) :
    AEStronglyMeasurable (fun a => deriv (fun w => F w a) z) μ := by
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z)
    (f := fun w a => slope (fun v => F v a) z w)
  · intro w
    simpa only [slope_def_module] using
      ((hF w).fun_sub (hF z)).fun_const_smul ((w - z)⁻¹)
  · filter_upwards [hhol] with a ha
    exact (ha.differentiableAt (hU.mem_nhds hz)).hasDerivAt.tendsto_slope

/-- Holomorphy under an actual integrable uniform bound. The local derivative domination is
derived from the Cauchy estimate, not supplied by the caller. -/
theorem differentiableOn_integral_of_holomorphic_dominated
    {F : ℂ → α → E} {U : Set ℂ} {bound : α → ℝ} (hU : IsOpen U)
    (hF : ∀ z, AEStronglyMeasurable (F z) μ)
    (hhol : ∀ᵐ a ∂μ, DifferentiableOn ℂ (fun z => F z a) U)
    (hbound : ∀ᵐ a ∂μ, ∀ z ∈ U, ‖F z a‖ ≤ bound a)
    (hint : Integrable bound μ) :
    DifferentiableOn ℂ (fun z => ∫ a, F z a ∂μ) U := by
  intro z hz
  obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  let r : ℝ := ε / 3
  have hr : 0 < r := by dsimp [r]; positivity
  have hball (w : ℂ) (hw : w ∈ ball z r) : closedBall w r ⊆ U := by
    intro v hv
    apply hε
    have hvw : dist v w ≤ r := mem_closedBall.mp hv
    have hwz : dist w z < r := mem_ball.mp hw
    have htriangle := dist_triangle v w z
    rw [mem_ball]
    dsimp [r] at *
    linarith
  have hmem (w : ℂ) (hw : w ∈ ball z r) : w ∈ U :=
    hball w hw (mem_closedBall_self hr.le)
  have hFint : Integrable (F z) μ := hint.mono' (hF z) (hbound.mono fun _ ha => ha z hz)
  have hderivmeas := aestronglyMeasurable_complex_deriv_parameter hU hF hhol hz
  have hderivbound : ∀ᵐ a ∂μ, ∀ w ∈ ball z r,
      ‖deriv (fun v => F v a) w‖ ≤ bound a / r := by
    filter_upwards [hhol, hbound] with a ha hb w hw
    rw [← Complex.cderiv_eq_deriv hU ha hr (hball w hw)]
    exact Complex.norm_cderiv_le hr (fun v hv => hb v (hball w hw (sphere_subset_closedBall hv)))
  have hderiv : ∀ᵐ a ∂μ, ∀ w ∈ ball z r,
      HasDerivAt (fun v => F v a) (deriv (fun v => F v a) w) w := by
    filter_upwards [hhol] with a ha w hw
    exact (ha.differentiableAt (hU.mem_nhds (hmem w hw))).hasDerivAt
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds z hr) (Eventually.of_forall hF) hFint hderivmeas
    hderivbound (hint.div_const r) hderiv).2.differentiableAt).differentiableWithinAt

end WP.Analysis
