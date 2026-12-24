import Papers.WP.Proof.Local.RadialHeadDensity
import Batteries.Tactic.OpenPrivate

/-! Untag the uniform root and rescale the original measured quotient. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped Topology ENNReal NNReal unitInterval

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open WP.V5.Brownian WP.V5.Brownian.TangentCoding WP.V5.Brownian.BC
open WP.V5.MeasuredGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Distance to the root, pushed forward with the given mass measure. -/
def radialLaw (X : PointedMeasured) : Measure ℝ := X.measure.map (fun x : X => dist x X.root)

open private contourDistance measurable_contourDistance from
Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalFiniteSnakeUniformDistances

set_option maxHeartbeats 500000 in
-- Compare the rotated quotient readout on both factors of the contour law.
theorem unmarked_contour_ac (hMin : PublishedBrownianMinimumDistanceLaw) :
    ∀ᵐ w ∂normalizedFiniteSnakeLaw.toMeasure,
      (volume : Measure I).map (fun t => originalZeroRootDistance (w, t)) ≪
        (volume : Measure ℝ) := by
  let μ := normalizedFiniteSnakeLaw.toMeasure
  have hh := (Measure.measurePreserving_swap (μ := (volume : Measure I)) (ν := μ)
    ).quasiMeasurePreserving.ae (marked_sphere_radial_ac hMin)
  obtain ⟨r, hr⟩ := (Measure.ae_ae_of_ae_prod hh).exists
  have hm : MeasurePreserving (recodeUnitFiniteSnake r) μ μ :=
    ⟨measurable_recodeUnitFiniteSnake r, normalizedFiniteSnakeLaw_recode_law r⟩
  refine ae_mapped_ac hm originalZeroRootDistance measurable_originalZeroRootDistance ?_
  filter_upwards [hr, normalizedFiniteSnakeLaw_ae_recodeUnitFiniteSnake_chainEDistance r]
    with w hw he
  let D (t : I) := contourDistance w r t
  have hD : Measurable D := by
    let f (t : I) : RealCode × I × I := (w, r, t)
    have hf : Measurable f := measurable_const.prodMk (measurable_const.prodMk measurable_id)
    change Measurable ((fun u : RealCode × I × I => contourDistance u.1 u.2.1 u.2.2) ∘ f)
    exact measurable_contourDistance.comp hf
  have h (t : I) : originalZeroRootDistance (recodeUnitFiniteSnake r w, t) =
      D (finiteContourRotate r t) := by
    have he' := he 0 t
    rw [finiteContourRotate_zero] at he'
    exact congrArg ENNReal.toReal he'
  simp_rw [h]
  change (volume : Measure I).map (D ∘ finiteContourRotate r) ≪ _
  rw [← Measure.map_map hD (measurable_finiteContourRotate r),
    (measurePreserving_finiteContourRotate r).map_eq]
  exact hw

theorem finite_sphere_radialLaw (w : RealCode) :
    radialLaw (finiteCodePointedMeasured 1 zero_le_one w.1 w.2 w.2.continuous).toPointedMeasured =
      (volume : Measure I).map (fun t => originalZeroRootDistance (w, t)) := by
  let X := finiteCodePointedMeasured 1 zero_le_one w.1 w.2 w.2.continuous
  let p := realFiniteCodeProjection 1 zero_le_one w.1 w.2
  have hp : Measurable p := (continuous_realFiniteCodeProjection _ _ _ _ w.2.continuous).measurable
  have hd : Measurable (fun x : X => dist x X.root) :=
    (continuous_id.dist continuous_const).measurable
  change (((volume : Measure ℝ).restrict (Icc 0 1)).map p).map (fun x : X => dist x X.root) = _
  rw [Measure.map_map hd hp, ← unitInterval.measurePreserving_coe.map_eq,
    Measure.map_map (hd.comp hp) unitInterval.measurePreserving_coe.measurable]
  apply congrArg (Measure.map · _)
  funext t
  change dist (p t) (p 0) = _
  rw [dist_comm]
  have h₀ : clampedFiniteTime 1 zero_le_one 0 = (0 : I) :=
    clampedFiniteTime_mem 1 zero_le_one (0 : I)
  unfold p realFiniteCodeProjection
  rw [h₀, clampedFiniteTime_mem 1 zero_le_one t]
  rfl

theorem scaled_radial_ac (X : ProperPointedMeasured) (a : ℝ) (ha : 0 < a) (b : ℝ≥0)
    (h : radialLaw X.toPointedMeasured ≪ (volume : Measure ℝ)) :
    radialLaw (scaleProper a ha b X).toPointedMeasured ≪ (volume : Measure ℝ) := by
  have hf : Measurable (fun x : X => dist x X.root) :=
    (continuous_id.dist continuous_const).measurable
  have hg : Measurable (fun x : ℝ => a * x) := measurable_const.mul measurable_id
  have h' := h.map hg
  rw [Real.map_volume_mul_left ha.ne'] at h'
  have hmul (c : ℝ≥0∞) : c • (volume : Measure ℝ) ≪ (volume : Measure ℝ) := by
    intro s hs
    rw [Measure.smul_apply, hs, smul_zero]
  have hs := (h'.trans (hmul _)).smul (b : ℝ≥0∞)
  unfold radialLaw at hs
  rw [Measure.map_map hg hf, ← Measure.map_smul _ (hg.comp hf).aemeasurable] at hs
  exact hs.trans (hmul _)

theorem scaled_sphere_radial_ac (hMin : PublishedBrownianMinimumDistanceLaw)
    (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ)) :
    ∀ᵐ w ∂normalizedFiniteSnakeLaw.toMeasure,
      radialLaw (scaledUnitSphere Λ hΛ w).toPointedMeasured ≪ (volume : Measure ℝ) := by
  filter_upwards [unmarked_contour_ac hMin] with w hw
  apply scaled_radial_ac
  exact (finite_sphere_radialLaw w).symm ▸ hw

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
