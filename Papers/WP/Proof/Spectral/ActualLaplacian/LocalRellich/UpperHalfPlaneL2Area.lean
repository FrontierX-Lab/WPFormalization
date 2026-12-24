import Papers.WP.Proof.Geometry.ActualFilledWeightArea.UpperPlane
import Mathlib.MeasureTheory.Function.L2Space

/-! Exact Euclidean and hyperbolic L² integral dictionaries for the original upper plane. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set
open scoped ENNReal UpperHalfPlane

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.V5.Spectral.FilledWeightArea

/-- Multiplying by the literal square height cancels the Poincaré
measure even for nonnegative functions with possibly infinite integral. -/
theorem lintegral_upper_y_sq_cancel {F : ℂ → ℝ≥0∞} (hF : Measurable F)
    (hZero : ∀ z : ℂ, z.im ≤ 0 → F z = 0) :
    (∫⁻ z : ℍ, ENNReal.ofReal (z.im ^ 2) * F (z : ℂ)) = ∫⁻ z : ℂ, F z := by
  let U : Set ℂ := {z | 0 < z.im}
  let ρ (z : ℂ) := ENNReal.ofReal (1 / z.im ^ 2)
  let G (z : ℂ) := ENNReal.ofReal (z.im ^ 2) * F z
  have hU : MeasurableSet U := (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have hρ : Measurable ρ := by unfold ρ; fun_prop
  have hG : Measurable G := (show Measurable (fun z : ℂ ↦ ENNReal.ofReal (z.im ^ 2)) by
    fun_prop).mul hF
  have hMap : Measure.map ((↑) : ℍ → ℂ) volume = (volume.withDensity ρ).restrict U :=
    original_upperplane_area_map
  calc
    _ = ∫⁻ z : ℂ, G z ∂((volume : Measure ℂ).withDensity ρ).restrict U := by
      rw [← hMap, lintegral_map hG UpperHalfPlane.measurable_coe]
      rfl
    _ = ∫⁻ z in U, (ρ * G) z := by
      rw [restrict_withDensity hU, lintegral_withDensity_eq_lintegral_mul _ hρ hG]
    _ = ∫⁻ z in U, F z := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hU] with z hz
      change ENNReal.ofReal (1 / z.im ^ 2) * (ENNReal.ofReal (z.im ^ 2) * F z) = F z
      have hp : 0 < z.im := hz
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / z.im ^ 2)]
      simp [hp.ne']
    _ = _ := by
      rw [← lintegral_indicator hU]
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ U
      · exact indicator_of_mem hz _
      · rw [indicator_of_notMem hz, hZero z (le_of_not_gt hz)]

/-- The ordinary complex L² norm computed with its actual representative. -/
theorem complexLp_norm_sq_eq_integral {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f : A → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂μ := by
  have hSelf : ‖hf.toLp f‖ ^ 2 = (inner ℂ (hf.toLp f) (hf.toLp f)).re :=
    norm_sq_eq_re_inner (𝕜 := ℂ) _
  rw [hSelf, L2.inner_def]
  have he : (fun z ↦ inner ℂ ((hf.toLp f) z) ((hf.toLp f) z)) =ᵐ[μ]
      (fun z ↦ ((‖f z‖ ^ 2 : ℝ) : ℂ)) := by
    filter_upwards [hf.coeFn_toLp] with z hz
    rw [hz, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  rw [integral_congr_ae he]
  simp only [integral_complex_ofReal, Complex.ofReal_re]

end WP.V5.Task2.CriticalMoving.ActualOperator
