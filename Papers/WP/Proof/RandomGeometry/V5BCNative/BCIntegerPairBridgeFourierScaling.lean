import Papers.WP.Proof.RandomGeometry.V5BCNative.BCIntegerPairBridgeFourier

/-! The change of variables on the actual two-dimensional Fourier square. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC

/-- The fixed Fourier window enlarged by the positive scale `a`. -/
def integerBridgeScaledWindow (a : ℝ) : Measure ℝ :=
  volume.restrict (Ioc (-Real.pi * a) (Real.pi * a))

/-- The exact scaling of the one-dimensional restricted Fourier window. -/
theorem integerBridgeScaledWindow_map_div {a : ℝ} (ha : 0 < a) :
    (integerBridgeScaledWindow a).map (fun x => x * a⁻¹) =
      ENNReal.ofReal a • integerBridgeFourierWindow := by
  let g (x : ℝ) := x * a⁻¹
  have hg : Measurable g := by unfold g; fun_prop
  have hPre : g ⁻¹' Ioc (-Real.pi) Real.pi = Ioc (-Real.pi * a) (Real.pi * a) := by
    ext x
    change (-Real.pi < x * a⁻¹ ∧ x * a⁻¹ ≤ Real.pi) ↔
      (-Real.pi * a < x ∧ x ≤ Real.pi * a)
    rw [← div_eq_mul_inv, lt_div_iff₀ ha, div_le_iff₀ ha]
  have hOrder : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  unfold integerBridgeScaledWindow integerBridgeFourierWindow
  rw [← hPre, ← Measure.restrict_map hg measurableSet_Ioc, Set.uIoc_of_le hOrder]
  change ((volume : Measure ℝ).map (fun x => x * a⁻¹)).restrict _ = _
  rw [Real.map_volume_mul_right (inv_ne_zero ha.ne'), inv_inv, abs_of_pos ha,
    Measure.restrict_smul]

/-- The exact two-dimensional change of variables, expressed over the
original square and the volume measure of the frequency plane. -/
theorem integerPairBridgeFourier_scale {a : ℝ} (ha : 0 < a) (f : ℝ × ℝ → ℂ)
    (hf : Measurable f) :
    (∫ x, ((Ioc (-Real.pi * a) (Real.pi * a)) ×ˢ
        (Ioc (-Real.pi * a) (Real.pi * a))).indicator
          (fun y : ℝ × ℝ => f (y.1 * a⁻¹, y.2 * a⁻¹)) x
      ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) =
      (a^2 : ℝ) • ∫ x, f x ∂(integerBridgeFourierWindow.prod integerBridgeFourierWindow) := by
  let g (x : ℝ) := x * a⁻¹
  let scale (x : ℝ × ℝ) := (g x.1, g x.2)
  let J := Ioc (-Real.pi * a) (Real.pi * a)
  let ν := integerBridgeScaledWindow a
  let ρ := integerBridgeFourierWindow
  let : SFinite ν := by dsimp [ν, integerBridgeScaledWindow]; infer_instance
  let : SFinite ρ := by dsimp [ρ, integerBridgeFourierWindow]; infer_instance
  have hg : Measurable g := by unfold g; fun_prop
  have hScale : Measurable scale := (hg.comp measurable_fst).prodMk (hg.comp measurable_snd)
  have hMap : (ν.prod ν).map scale = (ENNReal.ofReal a)^2 • (ρ.prod ρ) := by
    change (ν.prod ν).map (Prod.map g g) = _
    rw [← Measure.map_prod_map ν ν hg hg]
    have h := integerBridgeScaledWindow_map_div ha
    change ν.map g = ENNReal.ofReal a • ρ at h
    rw [h, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, pow_two]
  have hJ : MeasurableSet (J ×ˢ J) := measurableSet_Ioc.prod measurableSet_Ioc
  change (∫ x, (J ×ˢ J).indicator (f ∘ scale) x ∂_) = _
  rw [integral_indicator hJ, ← Measure.prod_restrict]
  change (∫ x, f (scale x) ∂(ν.prod ν)) = _
  rw [← integral_map hScale.aemeasurable hf.aestronglyMeasurable]
  rw [hMap, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal ha.le]

end WP.V5.Brownian.BC
