import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeGaussianShear
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeGaussianDensity
import Mathlib.MeasureTheory.Group.Prod

/-! The Lebesgue density of the actual limiting two-coordinate endpoint law. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev a : ℝ := actualBCMarkedProjectionVariance (1, 0)
private abbrev d : ℝ := actualBCMarkedCovarianceDeterminant
private abbrev v : ℝ := d / a
private abbrev b : ℝ := actualBCMarkedCrossCovariance / a
private abbrev ρ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)

private theorem a_pos : 0 < a :=
  actualBCMarkedProjectionVariance_pos _ (Or.inl one_ne_zero)

private theorem v_pos : 0 < v := div_pos actualBCMarkedCovarianceDeterminant_pos a_pos

private def undoShear (x : ℝ × ℝ) : ℝ × ℝ := (x.1, x.2 - b * x.1)

private theorem undoShear_comp (x : ℝ × ℝ) :
    undoShear (actualMarkedBridgeGaussianShear x) = x := by
  change (x.1, x.2 + b * x.1 - b * x.1) = x
  simp

/-- The exact finite covariance shear preserves product Lebesgue measure. -/
theorem measurePreserving_actualMarkedBridgeGaussianShear :
    MeasurePreserving actualMarkedBridgeGaussianShear ρ ρ := by
  change MeasurePreserving (fun x : ℝ × ℝ => (x.1, x.2 + b * x.1)) ρ ρ
  refine MeasurePreserving.skew_product (g := fun x y : ℝ => y + b * x)
    (MeasurePreserving.id (volume : Measure ℝ)) ?_ ?_
  · change Measurable (fun x : ℝ × ℝ => x.2 + b * x.1)
    fun_prop
  · exact Eventually.of_forall fun x => map_add_right_eq_self volume (b * x)

private theorem shear_withDensity (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (ρ.withDensity f).map actualMarkedBridgeGaussianShear =
      ρ.withDensity (f ∘ undoShear) := by
  have hT := measurePreserving_actualMarkedBridgeGaussianShear
  have hS : Measurable undoShear := by unfold undoShear; fun_prop
  ext E hE
  rw [Measure.map_apply hT.measurable hE, withDensity_apply _ (hT.measurable hE),
    withDensity_apply _ hE]
  let g := E.indicator (f ∘ undoShear)
  have hg : Measurable g := (hf.comp hS).indicator hE
  have hComp :
      (actualMarkedBridgeGaussianShear ⁻¹' E).indicator f =
        g ∘ actualMarkedBridgeGaussianShear := by
    funext x
    by_cases hx : actualMarkedBridgeGaussianShear x ∈ E
    · simp [g, hx, undoShear_comp]
    · simp [g, hx]
  rw [← lintegral_indicator (hT.measurable hE), ← lintegral_indicator hE, hComp]
  change (∫⁻ x, g (actualMarkedBridgeGaussianShear x) ∂ρ) = ∫⁻ x, g x ∂ρ
  rw [← lintegral_map hg hT.measurable, hT.map_eq]

private theorem prod_pdf_undoShear (x : ℝ × ℝ) :
    gaussianPDF 0 a.toNNReal (undoShear x).1 * gaussianPDF 0 v.toNNReal (undoShear x).2 =
      ENNReal.ofReal (actualMarkedBridgeGaussianDensity x) := by
  have hav : a * v = d := by
    change a * (d / a) = d
    field_simp [a_pos.ne']
  have hT : 0 ≤ (2 * Real.pi) := by positivity
  have hS : Real.sqrt (2 * Real.pi * a) * Real.sqrt (2 * Real.pi * v) =
      2 * Real.pi * Real.sqrt d := by
    rw [← Real.sqrt_mul (by positivity [a_pos] : 0 ≤ 2 * Real.pi * a)]
    rw [show (2 * Real.pi * a) * (2 * Real.pi * v) = (2 * Real.pi)^2 * d by
      calc
        _ = (2 * Real.pi)^2 * (a * v) := by ring
        _ = _ := by rw [hav]]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hT]
  simp only [gaussianPDF, gaussianPDFReal, Real.coe_toNNReal a a_pos.le,
    Real.coe_toNNReal v v_pos.le, sub_zero, undoShear]
  rw [← ENNReal.ofReal_mul (by positivity [a_pos])]
  congr 1
  change (Real.sqrt (2 * Real.pi * a))⁻¹ * Real.exp (-x.1^2 / (2 * a)) *
      ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x.2 - b * x.1)^2 / (2 * v))) =
    Real.exp (-x.1^2 / (2 * a) - (x.2 - b * x.1)^2 / (2 * v)) /
      (2 * Real.pi * Real.sqrt d)
  rw [show -x.1^2 / (2 * a) - (x.2 - b * x.1)^2 / (2 * v) =
      -x.1^2 / (2 * a) + -(x.2 - b * x.1)^2 / (2 * v) by ring,
    Real.exp_add, div_eq_mul_inv, ← hS, mul_inv]
  ring

/-- The density in the actual local limit gives the same Gaussian probability measure. -/
theorem actualMarkedBridgeGaussianMeasure_eq_density :
    actualMarkedBridgeGaussianMeasure =
      (ρ.withDensity (fun x => ENNReal.ofReal (actualMarkedBridgeGaussianDensity x))).map
        actualMarkedBridgePack := by
  have ha : a.toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr a_pos)
  have hv : v.toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr v_pos)
  rw [actualMarkedBridgeGaussianMeasure_eq_map_shear, ← Measure.map_map
    continuous_actualMarkedBridgePack.measurable
    continuous_actualMarkedBridgeGaussianShear.measurable]
  congr 1
  unfold actualMarkedBridgeIndependentGaussian
  rw [gaussianReal_of_var_ne_zero _ ha, gaussianReal_of_var_ne_zero _ hv,
    prod_withDensity (by fun_prop) (by fun_prop)]
  rw [shear_withDensity (fun z => gaussianPDF 0 a.toNNReal z.1 *
    gaussianPDF 0 v.toNNReal z.2) (by fun_prop)]
  congr 1
  funext x
  exact prod_pdf_undoShear x

end WP.V5.Brownian.BC.OrdinaryOffspring
