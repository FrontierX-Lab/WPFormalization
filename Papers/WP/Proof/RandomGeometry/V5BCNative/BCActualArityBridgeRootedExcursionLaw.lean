import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualArityBridgeUniformRootedHeight
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalScalarVervaatPathLaw

/-! The actual centered arity bridge, rooted at its circular minimum, has the
full original excursion law at the genuine arity standard-deviation scale. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory WP.Probability.Wiener WP.V5.Brownian.TangentCoding
open scoped NNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open WP.V5.Brownian.MeasuredReroot

private abbrev Time := Icc (0 : ℝ) 1
private abbrev Path := C(Time, ℝ)
private abbrev Circle := AddCircle (1 : ℝ)
private abbrev W := standardWienerPathLaw.toMeasure

private theorem actualArityBridgePeriodic_smul (b : ℝ) (p : Path) :
    actualArityBridgePeriodic (b • p) = b • actualArityBridgePeriodic p := by
  ext u
  let r := AddCircle.equivIco (1 : ℝ) 0 u
  let t : Time := ⟨r, r.2.1, by simpa only [zero_add] using r.2.2.le⟩
  have hu : (t.val : Circle) = u := AddCircle.coe_equivIco
  rw [← hu, ContinuousMap.smul_apply, actualArityBridgePeriodic_apply,
    actualArityBridgePeriodic_apply]
  simp only [actualArityBridgeEndpointCentered, ContinuousMap.coe_mk,
    ContinuousMap.smul_apply, smul_eq_mul]
  ring

private theorem actualArityBridgeCircularMinimum_smul (b : ℝ) (hb : 0 < b) (p : Path) :
    actualArityBridgeCircularMinimum (b • p) = actualArityBridgeCircularMinimum p := by
  let E (x : Path) : C(ℝ, ℝ) :=
    ⟨fun t => actualArityBridgePeriodic x (t : Circle),
      (actualArityBridgePeriodic x).continuous.comp (AddCircle.continuous_mk' 1)⟩
  change ((originalContourLabelFirstMinimum (E (b • p)) : ℝ) : Circle) =
    ((originalContourLabelFirstMinimum (E p) : ℝ) : Circle)
  have hE : E (b • p) = b • E p := by
    ext t
    change actualArityBridgePeriodic (b • p) (t : Circle) =
      (b • actualArityBridgePeriodic p) (t : Circle)
    rw [actualArityBridgePeriodic_smul]
  rw [hE, originalContourLabelFirstMinimum_smul _ b hb]

private theorem shiftedAtMinimum_smul (b : ℝ) (hb : 0 < b) (p : Path) :
    shiftedAtMinimum (b • p) = b • shiftedAtMinimum p := by
  unfold shiftedAtMinimum
  rw [actualArityBridgeCircularMinimum_smul b hb]
  ext t
  simp only [actualArityBridgeCircularRotation, ContinuousMap.coe_mk,
    actualArityBridgePeriodic_smul, ContinuousMap.smul_apply, smul_eq_mul, mul_sub]

/-- The centered original arity law is exactly the original scalar law multiplied
by the arity standard deviation, on the same physical unit interval. -/
theorem actualMarkedBridgeWienerLaw_zero_eq_originalScalar_scaled :
    (actualMarkedBridgeWienerLaw 0 : Measure Path) =
      originalUnitScalarPathLaw.map (fun p : Path => arityScale • p) := by
  let A (p : C(Iic (1 : ℝ≥0), ℝ)) := attachScalarBridgeEndpoints 1 0 (0, p)
  have hA : Measurable A := (measurable_attachScalarBridgeEndpoints 1 0).comp
    measurable_prodMk_left
  have hAeq : A = id := by
    funext p
    ext t
    change 0 + ((t.val : ℝ) / (1 : ℝ≥0)) * (0 - 0) + p t = p t
    simp
  have hB := measurable_wienerCompactBridge 1
  have hU := measurable_originalScalarUnitPath 1 rfl
  have hS : Measurable (fun p : Path => arityScale • p) :=
    ((continuous_const : Continuous (fun _ : Path => arityScale)).smul
      (continuous_id : Continuous (fun p : Path => p))).measurable
  change W.map (actualMarkedBridgeWiener 0) =
    (((W.map (wienerCompactBridge 1)).map A).map (originalScalarUnitPath 1 rfl)).map _
  rw [hAeq, Measure.map_id, Measure.map_map hU hB, Measure.map_map hS (hU.comp hB)]
  congr 1
  funext w
  ext t
  change arityScale * (w t.val.toNNReal - t.val * w 1) + t.val * 0 =
    arityScale * (w t.val.toNNReal - ((t.val.toNNReal : ℝ) / (1 : ℝ≥0)) * w 1)
  simp [Real.coe_toNNReal _ t.2.1]

/-- The full continuous path of the original centered arity bridge at its
actual minimum is the scaled original normalized radial lifetime. -/
theorem actual_minimumRootedArityBridge_excursion_path_law :
    (actualMarkedBridgeWienerLaw 0 : Measure Path).map shiftedAtMinimum =
      normalizedExcursionRadialBridgeLaw.toMeasure.map
        (fun e => arityScale • originalNormalizedRadialUnitPath e) := by
  have hPos : 0 < arityScale :=
    Real.sqrt_pos_of_pos (actualBCMarkedProjectionVariance_pos (1, 0) (Or.inl one_ne_zero))
  have hS : Measurable (fun p : Path => arityScale • p) :=
    ((continuous_const : Continuous (fun _ : Path => arityScale)).smul
      (continuous_id : Continuous (fun p : Path => p))).measurable
  have hRoot : Measurable shiftedAtMinimum := measurable_originalMinimumRootedScalarUnitPath
  rw [actualMarkedBridgeWienerLaw_zero_eq_originalScalar_scaled, Measure.map_map hRoot hS]
  have hEq : shiftedAtMinimum ∘ (fun p : Path => arityScale • p) =
      (fun p : Path => arityScale • p) ∘ originalMinimumRootedScalarUnitPath := by
    funext p
    exact shiftedAtMinimum_smul arityScale hPos p
  rw [hEq, ← Measure.map_map hS measurable_originalMinimumRootedScalarUnitPath,
    originalMinimumRootedScalarUnitPath_law, Measure.map_map hS
      measurable_originalNormalizedRadialUnitPath]
  rfl

end WP.V5.Brownian.BC.OrdinaryOffspring
