import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneRadialWienerCanonical
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ScaledPlaneSnakeLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.WienerAncestorLowWindows

/-! The two independent, anchored BES(3) paths are invariant under the
original plane time–height dilation. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open MeasureTheory ProbabilityTheory WithLp WP.Probability.Wiener
open scoped NNReal

namespace WP.V5.Brownian.TangentCoding

private def rescaleCoordinates (a : ℝ≥0) (B : RadialWienerCoordinates) : RadialWienerCoordinates :=
  fun i => wienerRescale a (B i)

private theorem measurable_rescaleCoordinates (a : ℝ≥0) : Measurable (rescaleCoordinates a) :=
  measurable_pi_iff.mpr fun i => (measurable_wienerRescale a).comp (measurable_pi_apply i)

private theorem radialWienerCoordinatesLaw_map (a : ℝ≥0) (ha : 0 < a) :
    radialWienerCoordinatesLaw.map (rescaleCoordinates a) = radialWienerCoordinatesLaw := by
  let W := standardWienerPathLaw.toMeasure
  have hW : W.map (wienerRescale a) = W := standardWienerPathLaw_map_rescale a ha
  let _ : IsProbabilityMeasure (W.map (wienerRescale a)) := hW.symm ▸ inferInstanceAs (IsProbabilityMeasure W)
  change (Measure.pi (fun _ : Fin 3 => W)).map (fun (B : RadialWienerCoordinates) i => wienerRescale a (B i)) = _
  rw [Measure.pi_map_pi (f := fun _ : Fin 3 => wienerRescale a) (fun _ => (measurable_wienerRescale a).aemeasurable)]
  simp only [hW, radialWienerCoordinatesLaw, W]

private theorem radialWiener_rescale (a : ℝ≥0) (B : RadialWienerCoordinates) (t : ℝ≥0) :
    radialWiener (rescaleCoordinates a B) t = (a : ℝ)⁻¹ * radialWiener B (a ^ 2 * t) := by
  change ‖(toLp 2 (fun i : Fin 3 => (a : ℝ)⁻¹ * B i (a ^ 2 * t) - (a : ℝ)⁻¹ * B i (a ^ 2 * 0)) :
    EuclideanSpace ℝ (Fin 3))‖ = (a : ℝ)⁻¹ * ‖(toLp 2 (fun i : Fin 3 => B i (a ^ 2 * t) - B i 0) :
    EuclideanSpace ℝ (Fin 3))‖
  simp only [mul_zero, ← mul_sub]
  let v : Fin 3 → ℝ := fun i => B i (a ^ 2 * t) - B i 0
  change ‖(toLp 2 ((a : ℝ)⁻¹ • v) : EuclideanSpace ℝ (Fin 3))‖ =
     (a : ℝ)⁻¹ * ‖(toLp 2 v : EuclideanSpace ℝ (Fin 3))‖
  rw [toLp_smul, norm_smul, Real.norm_eq_abs]
  have hNonneg : 0 ≤ (a : ℝ)⁻¹ := inv_nonneg.mpr a.property
  rw [abs_of_nonneg hNonneg]

private theorem toNNReal_radial_time (a : ℝ≥0) (t : ℝ) :
    ((a : ℝ) ^ 2 * t).toNNReal = a ^ 2 * t.toNNReal := by
  rcases le_total 0 t with ht | ht
  · apply Subtype.ext
    change (((((a : ℝ) ^ 2) * t).toNNReal : ℝ≥0) : ℝ) = ((a ^ 2 * t.toNNReal : ℝ≥0) : ℝ)
    rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg (a : ℝ)) ht), NNReal.coe_mul, NNReal.coe_pow,
      Real.coe_toNNReal _ ht]
  · rw [Real.toNNReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ht),
      Real.toNNReal_of_nonpos ht, mul_zero]

private theorem planeRadialWiener_rescale (a : ℝ≥0) (b : RadialWienerCoordinates × RadialWienerCoordinates)
    (t : ℝ) :
    planeRadialWiener (Prod.map (rescaleCoordinates a) (rescaleCoordinates a) b) t =
      (a : ℝ)⁻¹ * planeRadialWiener b ((a : ℝ) ^ 2 * t) := by
  change radialWiener (rescaleCoordinates a b.1) t.toNNReal +
    radialWiener (rescaleCoordinates a b.2) (-t).toNNReal =
    (a : ℝ)⁻¹ * (radialWiener b.1 ((a : ℝ) ^ 2 * t).toNNReal +
      radialWiener b.2 (-((a : ℝ) ^ 2 * t)).toNNReal)
  rw [radialWiener_rescale, radialWiener_rescale, ← mul_add, ← mul_neg, toNNReal_radial_time, toNNReal_radial_time]

/-- Both independent actual BES(3) branches retain their joint law under
the left and right halves of the same original lifetime scaling. -/
theorem planeRadialWienerLaw_dilation (Λ : ℝ) (hΛ : 0 < Λ) :
    planeRadialWienerLaw.toMeasure.map (scaledRadialLifetime Λ) = planeRadialWienerLaw.toMeasure := by
  let a : ℝ≥0 := ((Λ ^ 2)⁻¹).toNNReal
  have hScale : 0 < (Λ ^ 2)⁻¹ := inv_pos.mpr (pow_pos hΛ 2)
  have ha : 0 < a := Real.toNNReal_pos.mpr hScale
  have haR : (a : ℝ) = (Λ ^ 2)⁻¹ := Real.coe_toNNReal _ hScale.le
  let f := rescaleCoordinates a
  let F := Prod.map f f
  let P := radialWienerCoordinatesLaw.prod radialWienerCoordinatesLaw
  have hf : Measurable f := measurable_rescaleCoordinates _
  have hF : Measurable F := hf.prodMap hf
  have hLaw : P.map F = P := by
    rw [← Measure.map_prod_map _ _ hf hf, radialWienerCoordinatesLaw_map a ha]
  have hComm : scaledRadialLifetime Λ ∘ planeRadialWiener = planeRadialWiener ∘ F := by
    funext b
    ext t
    change Λ ^ 2 * planeRadialWiener b (t / Λ ^ 4) = (planeRadialWiener (F b)) t
    rw [show F = Prod.map (rescaleCoordinates a) (rescaleCoordinates a) from rfl,
      planeRadialWiener_rescale, haR, inv_inv, inv_pow, ← pow_mul, div_eq_mul_inv,
      mul_comm t]
  change (P.map planeRadialWiener).map (scaledRadialLifetime Λ) = P.map planeRadialWiener
  rw [Measure.map_map (measurable_scaledRadialLifetime Λ) measurable_planeRadialWiener, hComm,
    ← Measure.map_map measurable_planeRadialWiener hF, hLaw]

/-- The same scaling invariance on the actual canonical transient subtype. -/
theorem originalPlaneTransientLifetimeLaw_dilation (hEscape : ClassicalRadialWienerEscapes) (Λ : ℝ)
    (hΛ : 0 < Λ) :
    (originalPlaneTransientLifetimeLaw hEscape).toMeasure.map (scaledPlaneSnakeLifetime Λ hΛ) =
      (originalPlaneTransientLifetimeLaw hEscape).toMeasure := by
  let _ : StandardBorelSpace PlaneSnakeTransientLifetime := planeTransientLifetime_standardBorel
  let d (X : PlaneSnakeTransientLifetime) : C(ℝ, ℝ) := X.val.val
  have hd : Measurable d := measurable_subtype_coe.comp measurable_subtype_coe
  have hi : Function.Injective d := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hD : MeasurableEmbedding d := hd.measurableEmbedding hi
  let ν := (originalPlaneTransientLifetimeLaw hEscape).toMeasure
  let f := scaledPlaneSnakeLifetime Λ hΛ
  have hf : Measurable f := measurable_scaledPlaneSnakeLifetime Λ hΛ
  have hSource : ν.map d = planeRadialWienerLaw.toMeasure := originalPlaneTransientLifetimeLaw_map hEscape
  apply hD.map_injective
  change (ν.map f).map d = ν.map d
  rw [Measure.map_map hd hf]
  change ν.map (scaledRadialLifetime Λ ∘ d) = ν.map d
  rw [← Measure.map_map (measurable_scaledRadialLifetime Λ) hd, hSource, planeRadialWienerLaw_dilation Λ hΛ]

end WP.V5.Brownian.TangentCoding
