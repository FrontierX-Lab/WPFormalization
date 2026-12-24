import Mathlib.MeasureTheory.Integral.Prod

/-! An integrable positive kernel diagonal can be integrated in either
order on its two independent spectral coefficient measures. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter

namespace WP.V5.Stage1.RegularizedHeat

/-- The separate point and continuous rows are jointly integrable on a
physical truncation as soon as their nonnegative diagonal is integrable. -/
theorem positive_two_diagonal_integral_swap
    {X Z W : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure X) (ν : Measure Z) (η : Measure W) [SFinite μ] [SFinite ν] [SFinite η]
    (A : X→Z→ℝ) (B : X→W→ℝ) (K : X→ℝ)
    (hAm : Measurable (Function.uncurry A)) (hBm : Measurable (Function.uncurry B))
    (hA₀ : ∀ x z, 0≤A x z) (hB₀ : ∀ x w, 0≤B x w)
    (hAi : ∀ x, Integrable (A x) ν) (hBi : ∀ x, Integrable (B x) η)
    (hK : Integrable K μ)
    (hDiag : ∀ x, (∫ z,A x z ∂ν)+(∫ w,B x w ∂η)=K x) :
    Integrable (Function.uncurry A) (μ.prod ν) ∧
      Integrable (Function.uncurry B) (μ.prod η) ∧
      (∫ x,K x ∂μ)=(∫ z,∫ x,A x z ∂μ ∂ν)+(∫ w,∫ x,B x w ∂μ ∂η) := by
  have hA (x : X) : 0≤∫ z,A x z ∂ν := integral_nonneg (hA₀ x)
  have hB (x : X) : 0≤∫ w,B x w ∂η := integral_nonneg (hB₀ x)
  have hIA : Integrable (fun x => ∫ z,A x z ∂ν) μ := by
    apply hK.mono' (hAm.stronglyMeasurable.integral_prod_right (ν:=ν)).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hA x),←hDiag x]
      exact le_add_of_nonneg_right (hB x)
  have hIB : Integrable (fun x => ∫ w,B x w ∂η) μ := by
    apply hK.mono' (hBm.stronglyMeasurable.integral_prod_right (ν:=η)).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hB x),←hDiag x]
      exact le_add_of_nonneg_left (hA x)
  have hAF : Integrable (Function.uncurry A) (μ.prod ν) := by
    apply (integrable_prod_iff hAm.aestronglyMeasurable).mpr
    exact ⟨ae_of_all _ hAi,by simpa only [Function.uncurry_apply_pair,Real.norm_of_nonneg (hA₀ _ _)] using hIA⟩
  have hBF : Integrable (Function.uncurry B) (μ.prod η) := by
    apply (integrable_prod_iff hBm.aestronglyMeasurable).mpr
    exact ⟨ae_of_all _ hBi,by simpa only [Function.uncurry_apply_pair,Real.norm_of_nonneg (hB₀ _ _)] using hIB⟩
  refine ⟨hAF,hBF,?_⟩
  simp_rw [←hDiag]
  rw [integral_add hIA hIB,integral_integral_swap hAF,integral_integral_swap hBF]

end WP.V5.Stage1.RegularizedHeat
