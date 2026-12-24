import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Tactic

/-! A measurable upper bound on the square of the directional derivative,
with the pointwise conformal change of coordinates. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace WP.V5.Spectral.PlanarCutoffs

private def step (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

private lemma step_lim : Tendsto step atTop (𝓝[≠] 0) := by
  exact tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall fun n => (step_pos n).ne'⟩

private lemma cstep_lim : Tendsto (fun n => (step n : ℂ)) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp
      (tendsto_nhds_of_tendsto_nhdsWithin
      step_lim)
  · exact Eventually.of_forall fun n => Complex.ofReal_ne_zero.mpr (step_pos n).ne'

def horizontalSq (F : ℂ → ℝ) (z : ℂ) : ℝ≥0∞ :=
  liminf (fun n => ENNReal.ofReal (((step n)⁻¹ * dist (F (z + (step n : ℂ))) (F z)) ^ 2)) atTop

theorem measurable_horizontalSq {F : ℂ → ℝ} (hF : Continuous F) :
    Measurable (horizontalSq F) := by
  unfold horizontalSq
  apply Measurable.liminf
  intro n
  fun_prop

theorem horizontal_deriv_sq_le (F : ℂ → ℝ) (z : ℂ) :
    ENNReal.ofReal ((deriv (fun t : ℝ => F (z + (t : ℂ))) 0) ^ 2) ≤ horizontalSq F z := by
  let f := fun t : ℝ => F (z + (t : ℂ))
  by_cases h : DifferentiableAt ℝ f 0
  · have hm := (h.hasDerivAt.tendsto_slope_zero.comp step_lim).norm
    have hlim : Tendsto (fun n => (step n)⁻¹ * dist (F (z + (step n : ℂ))) (F z))
        atTop (𝓝 ‖deriv f 0‖) := by
      simpa [f, Function.comp_def, norm_smul, Real.norm_eq_abs,
        abs_of_pos (step_pos _), dist_eq_norm] using hm
    have he := (ENNReal.tendsto_ofReal (hlim.pow 2)).liminf_eq
    rw [Real.norm_eq_abs,sq_abs] at he
    exact he.ge
  · change ENNReal.ofReal ((deriv f 0) ^ 2) ≤ _
    simp [deriv_zero_of_not_differentiableAt h]

theorem horizontalSq_le_of_local (F : ℂ → ℝ) {H : ℂ → ℂ} {z : ℂ}
    (h : DifferentiableAt ℂ H z) (K : ℝ)
    (hF : ∀ᶠ y in 𝓝 z, dist (F y) (F z) ≤ K * dist (H y) (H z)) :
    horizontalSq F z ≤ ENNReal.ofReal ((K * ‖deriv H z‖) ^ 2) := by
  have hm := (h.hasDerivAt.tendsto_slope_zero.comp cstep_lim).norm
  have hlim : Tendsto (fun n => (step n)⁻¹ * dist (H (z + step n)) (H z))
      atTop (𝓝 ‖deriv H z‖) := by
    simpa [Function.comp_def, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (step_pos _), dist_eq_norm] using hm
  have he := (ENNReal.tendsto_ofReal ((hlim.const_mul K).pow 2)).liminf_eq
  rw [← he]
  refine liminf_le_liminf ?_
  have ha : Tendsto (fun n => z + (step n : ℂ)) atTop (𝓝 z) := by
    simpa using (tendsto_nhds_of_tendsto_nhdsWithin cstep_lim).const_add z
  filter_upwards [ha.eventually hF] with n hn
  apply ENNReal.ofReal_le_ofReal
  have hi := inv_nonneg.mpr (step_pos n).le
  apply pow_le_pow_left₀ (mul_nonneg hi dist_nonneg)
  rw [mul_left_comm K]
  exact mul_le_mul_of_nonneg_left hn hi

theorem horizontalSq_zero {F : ℂ → ℝ} {z : ℂ}
    (hf : ∀ᶠ y in 𝓝 z, F y = 0) : horizontalSq F z = 0 := by
  have h := horizontalSq_le_of_local F (H := id) (z := z) differentiableAt_id 0
    (by filter_upwards [hf] with y hy; simp [hy,hf.self_of_nhds])
  exact le_zero_iff.mp (by simpa using h)

theorem complex_derivative_area (a : ℂ) :
    |((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det| = ‖a‖ ^ 2 := by
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
    Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖a‖)]

end WP.V5.Spectral.PlanarCutoffs
