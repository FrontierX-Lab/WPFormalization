import Math.Geometry.EuclideanGaussGreen.DirectionalChange
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped symmDiff

namespace WP.Geometry.Classical

/-- Before taking a derivative, the absolute integral of the unscaled
difference is controlled by the weighted set of changed memberships. -/
theorem abs_setIntegral_horizontal_difference_le (E : Set ℂ) (hE : MeasurableSet E)
    {φ : ℂ → ℝ} (hφ : Integrable φ volume) (h : ℝ) :
    |∫ z in E, φ (z + (h : ℂ)) - φ z| ≤
      ∫ z in horizontalChange E h, |φ z| := by
  let T : Set ℂ := (fun z : ℂ => z - (h : ℂ)) ⁻¹' E
  have hT : MeasurableSet T := hE.preimage (measurable_id.sub measurable_const)
  have hTranslate : Integrable (fun z : ℂ => φ (z + (h : ℂ))) volume := by
    exact hφ.comp_add_right (h : ℂ)
  have hShift :
      (∫ z in E, φ (z + (h : ℂ))) = ∫ z in T, φ z := by
    rw [← integral_indicator hE, ← integral_indicator hT]
    let ψ : ℂ → ℝ := E.indicator (fun z => φ (z + (h : ℂ)))
    change (∫ z, ψ z) = ∫ z, T.indicator φ z
    rw [← integral_sub_right_eq_self (μ := volume) ψ (h : ℂ)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      change E.indicator (fun w : ℂ => φ (w + (h : ℂ))) (z - (h : ℂ)) = T.indicator φ z
      by_cases hz : z - (h : ℂ) ∈ E
      · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ T from hz)]
        simp
      · rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ T from hz)]
  let D : ℂ → ℝ := fun z => T.indicator φ z - E.indicator φ z
  have hAbs : (fun z => ‖D z‖) = (T ∆ E).indicator (fun z => |φ z|) := by
    funext z
    by_cases ht : z ∈ T <;> by_cases he : z ∈ E <;>
      simp [D, ht, he, Set.mem_symmDiff, Real.norm_eq_abs]
  rw [integral_sub hTranslate.integrableOn hφ.integrableOn, hShift,
    ← integral_indicator hT, ← integral_indicator hE,
    ← integral_sub (hφ.indicator hT) (hφ.indicator hE)]
  change |∫ z, D z| ≤ _
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ z, ‖D z‖ := norm_integral_le_integral_norm _
    _ = _ := by
      rw [hAbs, symmDiff_comm]
      exact integral_indicator (horizontalChange_measurable hE h)

end WP.Geometry.Classical
