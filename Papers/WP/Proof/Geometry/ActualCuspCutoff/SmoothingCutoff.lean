import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The literal truncation of the heat-smoothed function in Appendix N.3.
The area loss is Markov's bound and the two directional energies obey the
exact slope factor, including points on the two truncation levels. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace WP.V5.Spectral.PlanarCutoffs

/-- The exact cutoff applied to the time-t heat output in the manuscript. -/
def smoothingClamp (α x : ℝ) : ℝ :=
  min 1 (max 0 ((x-α)/(1-2*α)))

theorem smoothing_clamp_range (α x : ℝ) : smoothingClamp α x ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem smoothing_clamp_one {α x : ℝ} (hα : α < 1/2) (hx : 1-α ≤ x) :
    smoothingClamp α x = 1 := by
  have hp : 0 < 1-2*α := by linarith
  apply min_eq_left
  apply le_trans _ (le_max_right _ _)
  exact (le_div_iff₀ hp).mpr (by linarith)

theorem smoothing_clamp_zero {α x : ℝ} (hα : α < 1/2) (hx : x ≤ α) :
    smoothingClamp α x = 0 := by
  have hp : 0 < 1-2*α := by linarith
  unfold smoothingClamp
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hp.le)]
  exact min_eq_right zero_le_one

/-- The exact scalar Lipschitz factor, on the full real line. -/
def smoothingClampLip (α : ℝ) (hα : α < 1/2) : NNReal :=
  ⟨(1-2*α)⁻¹,inv_nonneg.mpr (by linarith)⟩

theorem smoothing_clamp_lipschitz (α : ℝ) (hα : α < 1/2) :
    LipschitzWith (smoothingClampLip α hα) (smoothingClamp α) := by
  have hden : 0 < 1-2*α := by linarith
  have hlin : LipschitzWith (smoothingClampLip α hα) (fun x : ℝ => (x-α)/(1-2*α)) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq,Real.dist_eq,show (a-α)/(1-2*α)-(b-α)/(1-2*α)=(a-b)/(1-2*α) by ring,
      abs_div,abs_of_pos hden,div_eq_mul_inv]
    change _ ≤ (1-2*α)⁻¹*|a-b|
    rw [mul_comm]
  change LipschitzWith (smoothingClampLip α hα) (fun x => min (1:ℝ) (max 0 ((x-α)/(1-2*α))))
  simpa only [zero_max] using
    (LipschitzWith.const (1:ℝ) : LipschitzWith 0 (fun _ : ℝ => (1:ℝ))).min
      ((LipschitzWith.const (0:ℝ) : LipschitzWith 0 (fun _ : ℝ => (0:ℝ))).max hlin)

private theorem abs_deriv_comp_le_of_lipschitz (g : ℝ → ℝ) {x : ℝ}
    (hg : DifferentiableAt ℝ g x) {θ : ℝ → ℝ} {K : NNReal} (hθ : LipschitzWith K θ) :
    |deriv (θ ∘ g) x| ≤ (K:ℝ)*|deriv g x| := by
  by_cases hh : DifferentiableAt ℝ (θ ∘ g) x
  · have h1 := hh.hasDerivAt.tendsto_slope_zero.abs
    have h2 := hg.hasDerivAt.tendsto_slope_zero.abs.const_mul (K:ℝ)
    apply le_of_tendsto_of_tendsto h1 h2
    exact Eventually.of_forall fun t => by
      simp only [smul_eq_mul,Function.comp_apply,abs_mul]
      have h := hθ.dist_le_mul (g (x+t)) (g x)
      rw [Real.dist_eq,Real.dist_eq] at h
      exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)
  · rw [deriv_zero_of_not_differentiableAt hh,abs_zero]
    exact mul_nonneg K.2 (abs_nonneg _)

/-- The original two weak-derivative slopes satisfy the exact cutoff
factor. The a.e. line derivatives are well defined even on a level set. -/
theorem smoothing_clamp_lineDeriv_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (hα : α < 1/2) (u : E → ℝ) (p v : E) (hu : DifferentiableAt ℝ u p) :
    |lineDeriv ℝ (smoothingClamp α ∘ u) p v| ≤ (1-2*α)⁻¹ * |lineDeriv ℝ u p v| := by
  let g (t : ℝ) := u (p+t • v)
  have hg : DifferentiableAt ℝ g 0 := hu.lineDifferentiableAt
  exact abs_deriv_comp_le_of_lipschitz g hg (smoothing_clamp_lipschitz α hα)

/-- The cutoff leaves the unit plateau where the heat value is at least
(1-alpha), with the exact global Lipschitz factor of the manuscript. -/
theorem smoothed_cutoff_plateau {E : Type*} [PseudoEMetricSpace E] {u : E → ℝ} {M : NNReal}
    (α : ℝ) (hα : α < 1/2) (hLip : LipschitzWith M u)
    (S : Set E) (hHigh : ∀ x ∈ S, 1-α ≤ u x) :
    LipschitzWith (smoothingClampLip α hα*M) (smoothingClamp α ∘ u) ∧
    (∀ x, smoothingClamp α (u x) ∈ Icc 0 1) ∧
    (∀ x ∈ S, smoothingClamp α (u x) = 1) :=
  ⟨(smoothing_clamp_lipschitz α hα).comp hLip,fun x => smoothing_clamp_range α (u x),
    fun x hx => smoothing_clamp_one hα (hHigh x hx)⟩

/-- Markov support-area bound on the original measure. Any independent
heat mass preservation can be used directly on the integral at the right. -/
theorem smoothed_cutoff_support_area {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (α : ℝ) (hα₀ : 0 < α) (hα : α < 1/2) {u : E → ℝ} (hU : Measurable u) :
    μ {x | smoothingClamp α (u x) ≠ 0} ≤
      (ENNReal.ofReal α)⁻¹ * (∫⁻ x, ENNReal.ofReal (u x) ∂μ) := by
  calc
    _ ≤ μ {x | ENNReal.ofReal α ≤ ENNReal.ofReal (u x)} := by
      apply measure_mono
      intro x hx
      have hxu : α < u x := lt_of_not_ge (fun h => hx (smoothing_clamp_zero hα h))
      exact ENNReal.ofReal_le_ofReal hxu.le
    _ ≤ (∫⁻ x, ENNReal.ofReal (u x) ∂μ) / ENNReal.ofReal α :=
      meas_ge_le_lintegral_div (ENNReal.measurable_ofReal.comp hU).aemeasurable
        (ENNReal.ofReal_pos.mpr hα₀).ne' ENNReal.ofReal_ne_top
    _ = _ := by rw [div_eq_mul_inv,mul_comm]

/-- Exact Dirichlet-energy contraction factor for the truncation in any
literal coordinate patch, including a nonnegative metric density. -/
theorem smoothed_cutoff_coordinate_energy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (α : ℝ) (hα : α < 1/2)
    (u : E → ℝ) (hU : ∀ p, DifferentiableAt ℝ u p) (a b : E)
    (w : E → ℝ) (hW : ∀ p, 0 ≤ w p) :
    (∫⁻ p, ENNReal.ofReal (w p *
      ((lineDeriv ℝ (smoothingClamp α ∘ u) p a)^2+(lineDeriv ℝ (smoothingClamp α ∘ u) p b)^2)) ∂μ) ≤
      ENNReal.ofReal ((1-2*α)⁻¹^2) *
        (∫⁻ p, ENNReal.ofReal (w p*((lineDeriv ℝ u p a)^2+(lineDeriv ℝ u p b)^2)) ∂μ) := by
  have hK : 0 ≤ (1-2*α)⁻¹ := inv_nonneg.mpr (by linarith)
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro p
  have hSq (v : E) : (lineDeriv ℝ (smoothingClamp α ∘ u) p v)^2 ≤
      (1-2*α)⁻¹^2*(lineDeriv ℝ u p v)^2 := by
    have h := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hK (abs_nonneg _))).mpr
      (smoothing_clamp_lineDeriv_bound α hα u p v (hU p))
    simpa only [sq_abs,mul_pow] using h
  dsimp only
  rw [←ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ w p*((1-2*α)⁻¹^2*(lineDeriv ℝ u p a)^2+(1-2*α)⁻¹^2*(lineDeriv ℝ u p b)^2) :=
      mul_le_mul_of_nonneg_left (add_le_add (hSq a) (hSq b)) (hW p)
    _ = _ := by ring

end WP.V5.Spectral.PlanarCutoffs
