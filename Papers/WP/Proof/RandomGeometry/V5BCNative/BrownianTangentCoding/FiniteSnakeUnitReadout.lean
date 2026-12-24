import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ScaledFiniteSnakeLaw

/-! Read the exact original unit source from the finite part of the
continuous duration-scaled label coupling. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory

namespace WP.V5.Brownian.TangentCoding

private def scaleFiniteSnakePair (Λ : ℝ) (w : C(ℝ, ℝ) × C(ℝ, ℝ)) : C(ℝ, ℝ) × C(ℝ, ℝ) :=
  (scaledRadialLifetime Λ w.1, scaledFiniteSnakeLabels Λ w.2)

private theorem measurable_scaleFiniteSnakePair (Λ : ℝ) : Measurable (scaleFiniteSnakePair Λ) := by
  exact ((measurable_scaledRadialLifetime Λ).comp measurable_fst).prodMk
    ((measurable_scaledFiniteSnakeLabels Λ).comp measurable_snd)

private theorem scaleFiniteSnakePair_inv_comp {Λ : ℝ} (hΛ : 0 < Λ) :
    scaleFiniteSnakePair Λ⁻¹ ∘ scaleFiniteSnakePair Λ = id := by
  have hTime (t : ℝ) : (t / (Λ⁻¹) ^ 4) / Λ ^ 4 = t := by
    rw [div_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hΛ.ne'), div_one]
  funext w
  apply Prod.ext
  · apply ContinuousMap.ext
    intro t
    change (Λ⁻¹) ^ 2 * (Λ ^ 2 * w.1 ((t / (Λ⁻¹) ^ 4) / Λ ^ 4)) = w.1 t
    rw [hTime, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hΛ.ne'), one_mul]
  · apply ContinuousMap.ext
    intro t
    change Λ⁻¹ * (Λ * w.2 ((t / (Λ⁻¹) ^ 4) / Λ ^ 4)) = w.2 t
    rw [hTime, ← mul_assoc, inv_mul_cancel₀ hΛ.ne', one_mul]

private theorem finiteSnake_scaledJoint_readout {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : Ω → C(ℝ, ℝ)) (he : Measurable e)
    {T : ℝ} (hT : 0 ≤ T) :
    (P ⊗ₘ (finiteSnakeLabelKernelOnPaths hT).comap e he).map (fun w => (e w.1, w.2)) =
      (P.map e) ⊗ₘ finiteSnakeLabelKernelOnPaths hT := by
  have hRead : Measurable (fun w : Ω × C(ℝ, ℝ) => (e w.1, w.2)) :=
    (he.comp measurable_fst).prodMk measurable_snd
  ext S hS
  rw [Measure.map_apply hRead hS, Measure.compProd_apply (hRead hS), Measure.compProd_apply hS,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) he]
  rfl

/-- The finite marginal of the scaled excursion-label coupling, read at
unit duration, is the actual normalized snake law. -/
theorem finiteSnake_unitMarginal_of_scaled_lifetime {Ω ΩQ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩQ] (P : Measure Ω) [IsProbabilityMeasure P]
    {Λ : ℝ} (hΛ : 0 < Λ) (e : Ω → C(ℝ, ℝ)) (he : Measurable e)
    (heLaw : P.map e = (scaledExcursionRadialBridgeLaw Λ).toMeasure)
    (Q : Measure ΩQ) (f : ΩQ → C(ℝ, ℝ) × C(ℝ, ℝ)) (hf : Measurable f)
    (hFinite : Q.map f = (P ⊗ₘ (finiteSnakeLabelKernelOnPaths (pow_nonneg hΛ.le 4)).comap e he).map
      (fun w => (e w.1, w.2))) :
    Q.map (fun q => (scaledRadialLifetime Λ⁻¹ (f q).1, scaledFiniteSnakeLabels Λ⁻¹ (f q).2)) =
      normalizedFiniteSnakeLaw.toMeasure := by
  have hScale := normalizedFiniteSnakeLaw_dilation Λ hΛ
  change normalizedFiniteSnakeLaw.toMeasure.map (scaleFiniteSnakePair Λ) = _ at hScale
  have hFiniteLaw : Q.map f = normalizedFiniteSnakeLaw.toMeasure.map (scaleFiniteSnakePair Λ) := by
    rw [hFinite, finiteSnake_scaledJoint_readout P e he, heLaw, hScale]
    rfl
  change Q.map (scaleFiniteSnakePair Λ⁻¹ ∘ f) = _
  rw [← Measure.map_map (measurable_scaleFiniteSnakePair _) hf, hFiniteLaw,
    Measure.map_map (measurable_scaleFiniteSnakePair _) (measurable_scaleFiniteSnakePair _),
    scaleFiniteSnakePair_inv_comp hΛ, Measure.map_id]

end WP.V5.Brownian.TangentCoding
