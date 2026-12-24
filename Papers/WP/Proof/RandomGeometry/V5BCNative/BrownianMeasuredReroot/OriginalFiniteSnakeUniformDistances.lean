import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalFiniteSnakeMinimumDistances

/-! Identify the two original scalar laws in the Brownian minimum-point input
with their duration-one, normalized snake readouts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal unitInterval

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding WP.V5.Brownian.BC

private abbrev Paths := C(ℝ, ℝ) × C(ℝ, ℝ)

private def contourDistance (w : Paths) (r t : I) : ℝ :=
  (chainEDistance (finiteTreeSame 1 w.1) (finiteCost 1 w.2) r t).toReal

/-- Distance from contour time zero to one independent uniform volume mark,
on the literal normalized finite snake. -/
def originalZeroRootDistance (p : Paths × I) : ℝ :=
  contourDistance p.1 0 p.2

private theorem measurable_contourDistance :
    Measurable (fun p : Paths × (I × I) => contourDistance p.1 p.2.1 p.2.2) :=
  ENNReal.measurable_toReal.comp (measurable_marked_contour_chainEDistance 1)

set_option maxHeartbeats 1800000 in
-- Elaborate the measurable evaluation on the original contour-distance quotient.
theorem measurable_originalZeroRootDistance : Measurable originalZeroRootDistance := by
  let f : Paths × I → Paths × (I × I) := fun p => (p.1, 0, p.2)
  have hf : Measurable f := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  change Measurable ((fun p : Paths × (I × I) => contourDistance p.1 p.2.1 p.2.2) ∘ f)
  exact measurable_contourDistance.comp hf

set_option maxHeartbeats 1800000 in
-- Elaborate the same contour-distance map at the selected minimum time.
theorem measurable_originalMinimumRootDistance : Measurable originalMinimumRootDistance := by
  let f : Paths × I → Paths × (I × I) := fun p =>
    (p.1, originalContourLabelFirstMinimum p.1.2, p.2)
  have hf : Measurable f := measurable_fst.prodMk
    ((measurable_originalContourLabelFirstMinimum.comp measurable_fst.snd).prodMk measurable_snd)
  change Measurable ((fun p : Paths × (I × I) => contourDistance p.1 p.2.1 p.2.2) ∘ f)
  exact measurable_contourDistance.comp hf

/-- The left side of the printed minimum-point identity is the law of the
negative original global minimum. The second uniform mark is integrated out. -/
theorem original_minimumRoot_pair_scalar :
    let μ := normalizedFiniteSnakeLaw.toMeasure
    (μ.prod (volume : Measure (I × I))).map (fun p : Paths × (I × I) =>
      contourDistance p.1 (originalContourLabelFirstMinimum p.1.2) p.2.1) =
      μ.map (fun w : Paths => -minimumLabelValue w.2) := by
  intro μ
  let f : Paths × (I × I) → Paths × I := Prod.map id Prod.fst
  have hf : Measurable f := measurable_id.prodMap measurable_fst
  have hMark : (volume : Measure (I × I)).map Prod.fst = (volume : Measure I) := by
    rw [volume_eq_prod]
    exact measurePreserving_fst.map_eq
  have hMap : (μ.prod (volume : Measure (I × I))).map f = μ.prod volume := by
    rw [← map_prod_map μ volume measurable_id measurable_fst, Measure.map_id, hMark]
  change (μ.prod (volume : Measure (I × I))).map (originalMinimumRootDistance ∘ f) = _
  rw [← Measure.map_map measurable_originalMinimumRootDistance hf, hMap]
  exact normalizedFiniteSnakeLaw_minimumRootDistance_law

set_option maxHeartbeats 2000000 in
-- Compare the two Tonelli integrals for the original contour distance kernel.
/-- Two independent contour marks give the same scalar distance law as a
root at time zero and one uniform mark. The rotation acts on the original
lifetime and label paths and preserves the second mark's uniform measure. -/
theorem original_uniformRoot_pair_scalar :
    let μ := normalizedFiniteSnakeLaw.toMeasure
    (μ.prod (volume : Measure (I × I))).map (fun p : Paths × (I × I) =>
      contourDistance p.1 p.2.1 p.2.2) =
      (μ.prod (volume : Measure I)).map originalZeroRootDistance := by
  intro μ
  ext U hU
  let f : ℝ → ℝ≥0∞ := U.indicator 1
  have hf : Measurable f := measurable_one.indicator hU
  rw [← lintegral_indicator_one hU, ← lintegral_indicator_one hU,
    lintegral_map hf measurable_contourDistance,
    lintegral_map hf measurable_originalZeroRootDistance, volume_eq_prod]
  have hPair : Measurable (fun p : Paths × (I × I) => f (contourDistance p.1 p.2.1 p.2.2)) :=
    hf.comp measurable_contourDistance
  rw [lintegral_prod_symm (fun p : Paths × (I × I) =>
    f (contourDistance p.1 p.2.1 p.2.2)) hPair.aemeasurable]
  have hOuter : Measurable (fun q : I × I => ∫⁻ w, f (contourDistance w q.1 q.2) ∂μ) := by
    apply Measurable.lintegral_prod_left
    exact hPair
  rw [lintegral_prod _ hOuter.aemeasurable]
  suffices hFor : ∀ r : I, (∫⁻ t : I, ∫⁻ w, f (contourDistance w r t) ∂μ) =
      ∫⁻ p, f (originalZeroRootDistance p) ∂(μ.prod (volume : Measure I)) by
    simp_rw [hFor]
    rw [lintegral_const, measure_univ, mul_one]
  intro r
  let J (t : I) := ∫⁻ w, f (contourDistance w r t) ∂μ
  have hJ : Measurable J := by
    let A : Paths × I → Paths × (I × I) := fun p => (p.1, r, p.2)
    have hA : Measurable A := measurable_fst.prodMk
      (measurable_const.prodMk measurable_snd)
    exact (hPair.comp hA).lintegral_prod_left'
  have hChange : (∫⁻ t : I, J t) = ∫⁻ t : I, J (finiteContourRotate r t) := by
    conv_lhs => rw [← (measurePreserving_finiteContourRotate r).map_eq]
    exact lintegral_map hJ (measurable_finiteContourRotate r)
  change (∫⁻ t : I, J t) = _
  rw [hChange]
  rw [lintegral_prod_symm (fun p : Paths × I => f (originalZeroRootDistance p))
    (hf.comp measurable_originalZeroRootDistance).aemeasurable]
  apply lintegral_congr
  intro t
  have hRotation := normalizedFiniteSnakeLaw_ae_recodeUnitFiniteSnake_chainEDistance r
  calc
    _ = ∫⁻ w, f (originalZeroRootDistance (recodeUnitFiniteSnake r w, t)) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hRotation] with w hw
      have h := hw 0 t
      rw [finiteContourRotate_zero] at h
      exact congrArg (fun e : ℝ≥0∞ => f e.toReal) h.symm
    _ = ∫⁻ w, f (originalZeroRootDistance (w, t)) ∂(μ.map (recodeUnitFiniteSnake r)) :=
      (lintegral_map (hf.comp (measurable_originalZeroRootDistance.comp
        (measurable_id.prodMk measurable_const))) (measurable_recodeUnitFiniteSnake r)).symm
    _ = _ := by rw [normalizedFiniteSnakeLaw_recode_law r]

/-- The remaining printed scalar law is exactly the comparison of the
negative global label minimum with distance from time zero to a volume mark. -/
theorem publishedBrownianMinimumDistanceLaw_iff_original_scalar :
    PublishedBrownianMinimumDistanceLaw ↔
      normalizedFiniteSnakeLaw.toMeasure.map (fun w : Paths => -minimumLabelValue w.2) =
        (normalizedFiniteSnakeLaw.toMeasure.prod (volume : Measure I)).map
          originalZeroRootDistance := by
  change (normalizedFiniteSnakeLaw.toMeasure.prod (volume : Measure (I × I))).map
      (fun p : Paths × (I × I) => contourDistance p.1
        (originalContourLabelFirstMinimum p.1.2) p.2.1) =
    (normalizedFiniteSnakeLaw.toMeasure.prod (volume : Measure (I × I))).map
      (fun p : Paths × (I × I) => contourDistance p.1 p.2.1 p.2.2) ↔ _
  rw [original_minimumRoot_pair_scalar, original_uniformRoot_pair_scalar]

end WP.V5.Brownian.MeasuredReroot
