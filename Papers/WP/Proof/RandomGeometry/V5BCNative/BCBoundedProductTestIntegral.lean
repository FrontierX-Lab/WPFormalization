import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Conditional integral comparisons can be averaged over the original
base sample with their actual exceptional-set measures. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory

namespace WP.V5.Brownian.BC

variable {D A B : Type*} [MeasurableSpace D] [MeasurableSpace A] [MeasurableSpace B]

/-- The section errors of bounded tests against two independent clocks
integrate to an error between their actual product laws. -/
theorem abs_integral_prod_sub_le_of_section_bound (μ : Measure D) (ν : Measure A)
    (κ : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    {f : D × A → ℝ} {g : D × B → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M ε C : ℝ} (hfM : ∀ x, |f x| ≤ M) (hgM : ∀ y, |g y| ≤ M)
    {S : Set (D × A)} {T : Set D} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hBound : ∀ᵐ d ∂μ,
      |(∫ a, f (d,a) ∂ν) - (∫ b, g (d,b) ∂κ)| ≤
        ε + C * (ν.real (Prod.mk d ⁻¹' S) + T.indicator (fun _ => 1) d)) :
    |(∫ x, f x ∂μ.prod ν) - (∫ y, g y ∂μ.prod κ)| ≤
      ε + C * ((μ.prod ν).real S + μ.real T) := by
  have hfI : Integrable f (μ.prod ν) := Integrable.of_bound hf.aestronglyMeasurable M
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hfM x)
  have hgI : Integrable g (μ.prod κ) := Integrable.of_bound hg.aestronglyMeasurable M
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hgM x)
  let F (d : D) := ∫ a, f (d,a) ∂ν
  let G (d : D) := ∫ b, g (d,b) ∂κ
  let E (d : D) := ν.real (Prod.mk d ⁻¹' S)
  let H (d : D) := T.indicator (fun _ => (1 : ℝ)) d
  have hFi : Integrable F μ := hfI.integral_prod_left
  have hGi : Integrable G μ := hgI.integral_prod_left
  have hM : Measurable (fun d : D => ν (Prod.mk d ⁻¹' S)) := measurable_measure_prodMk_left hS
  have hEi : Integrable E μ := Integrable.of_bound hM.ennreal_toReal.aestronglyMeasurable 1
    (ae_of_all _ fun d => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  have hHi : Integrable H μ := (integrable_const _).indicator hT
  have hEiValue : ∫ d, E d ∂μ = (μ.prod ν).real S := by
    unfold E Measure.real
    rw [integral_toReal hM.aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _),
      Measure.prod_apply hS]
  rw [integral_prod f hfI, integral_prod g hgI]
  change |(∫ d, F d ∂μ) - (∫ d, G d ∂μ)| ≤ _
  rw [← integral_sub hFi hGi]
  calc
    |∫ d, (F-G) d ∂μ| ≤ ∫ d, ‖(F-G) d‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) (F-G)
    _ ≤ ∫ d, ε + C * (E d + H d) ∂μ := by
      have hEH : Integrable (fun d => E d + H d) μ := hEi.add hHi
      have hI : Integrable (fun d => ε + C * (E d + H d)) μ :=
        (integrable_const ε).add (hEH.const_mul C)
      apply integral_mono_ae (hFi.sub hGi).norm hI
      filter_upwards [hBound] with d hd
      exact (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using hd)
    _ = _ := by
      have hEH : Integrable (fun d => E d + H d) μ := hEi.add hHi
      rw [integral_add (integrable_const ε) (hEH.const_mul C),
        integral_const, integral_const_mul, integral_add hEi hHi, hEiValue]
      simp [H, integral_indicator_const _ hT, measureReal_def]

end WP.V5.Brownian.BC
