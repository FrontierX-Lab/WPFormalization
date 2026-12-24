import Papers.WP.Proof.RandomGeometry.V5BCNative.IntermediateGoodWindows
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalEmpiricalBorel
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneLocalLaw

/-! Match the uniform area root in (Y.13) to the distinguished root used
by the original Brownian-sphere/plane tangent coupling. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Set MeasureTheory WP.V5.MeasuredGeometry
open scoped Topology NNReal ENNReal unitInterval

namespace WP.V5.Brownian

open MeasuredReroot TangentCoding AnalyticClosure
open WP.V5.MeasuredGeometry.CompactProper WP.V5.MeasuredGeometry.CompactGlobal

/-- The two finite readouts use the same original contour root, metric and
natural measure. This identity holds at each prescribed root time. -/
theorem originalMeasuredSphereLimitAt_one_class_eq_measuredUnitSphereAt
    (w : LifetimeLabelPaths) (t : I) :
    toCompactGHP (originalMeasuredSphereLimitAt 1 zero_lt_one w t) = measuredUnitSphereAt w t := by
  let X := finiteCodePointedMeasured 1 zero_le_one w.1 w.2 w.2.continuous
  let U := (originalMeasuredSphereLimitAt 1 zero_lt_one w t).toPointedMeasured
  let V := (contourProbabilityCarrier (w,t) unitTimeProbability).toPointedMeasured
  let e : U ≃ V := Equiv.refl (FiniteCodeSpace 1 w.1 w.2)
  have hI : Isometry e := by
    apply Isometry.of_dist_eq
    intro x y
    change @dist X X.metric.toDist x y = 1 * @dist X X.metric.toDist x y
    rw [one_mul]
  apply Quot.sound
  refine ⟨⟨e,hI⟩,rfl,?_⟩
  change Measure.map (id : X → X) ((1 : ℝ≥0∞) • finiteCodeVolume 1 zero_le_one w.1 w.2) =
    (unitTimeProbability.map (unitContourProjection w)).toMeasure
  rw [Measure.map_id,one_smul,unitContourProjection_area]

private theorem scaledUnitSphere_class_eq
    (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ)) (w : LifetimeLabelPaths) :
    toProperGHP (scaledUnitSphere Λ hΛ w) =
      compactToProperClass (compactGHPRescale Λ hΛ (Λ^4) (measuredUnitSphereAt w 0)) := by
  rw [measuredUnitSphereAt_zero]
  rfl

private theorem intermediateBrownianSphere_class_eq
    (R α : ℝ) (hR : 0 < R) (hα : 0 < α) (w : LifetimeLabelPaths × I) :
    let Λ := (R / α * cWP).toNNReal
    toProperGHP (intermediateBrownianSphere R α hR hα w).toProper =
      compactToProperClass (compactGHPRescale Λ
        (Real.toNNReal_pos.mpr (mul_pos (div_pos hR hα) actual_cWP_pos)) (Λ^4)
        (measuredUnitSphereAt w.1 w.2)) := by
  intro Λ
  let a := R / α * cWP
  have ha : 0 < a := mul_pos (div_pos hR hα) actual_cWP_pos
  have hΛ : (Λ : ℝ) = a := Real.coe_toNNReal _ ha.le
  have hb : Λ^4 = ((cWP * R / α)^4).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_pow,hΛ,Real.coe_toNNReal _ (pow_nonneg (div_nonneg
      (mul_nonneg actual_cWP_pos.le hR.le) hα.le) 4)]
    congr 1
    dsimp [a]
    ring
  let ea : Ioi (0 : ℝ) := ⟨Λ,Real.toNNReal_pos.mpr ha⟩
  let eb : Ioi (0 : ℝ) := ⟨a,ha⟩
  have eab : ea = eb := Subtype.ext hΛ
  have hRescale : compactGHPRescale Λ (Real.toNNReal_pos.mpr ha) (Λ^4) =
      compactGHPRescale a ha (((cWP * R / α)^4).toNNReal) := by
    rw [hb]
    exact congrArg (fun x : Ioi (0 : ℝ) =>
      compactGHPRescale x.val x.property (((cWP * R / α)^4).toNNReal)) eab
  rw [hRescale,← originalMeasuredSphereLimitAt_one_class_eq_measuredUnitSphereAt]
  rfl

/-- The intermediate Brownian limit at the physical uniform area sample has
exactly the same full proper law used by the measured tangent coupling.
The only rerooting input is the classical finite multipointed invariance. -/
theorem intermediate_brownian_proper_law_of_original_mark_reroot
    (μ : Measure LifetimeLabelPaths) [IsProbabilityMeasure μ]
    (R α : ℝ) (hR : 0 < R) (hα : 0 < α) :
    let P := (μ.prod (volume : Measure I)).prod contourMarkLaw
    let Λ := (R / α * cWP).toNNReal
    let hΛ : 0 < (Λ : ℝ) := Real.toNNReal_pos.mpr (mul_pos (div_pos hR hα) actual_cWP_pos)
    (∀ n, P.map (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
      empiricalUnitSphereAt w.1.1 0 w.2 n) =
        P.map (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
          empiricalUnitSphereAt w.1.1 w.1.2 w.2 n)) →
    (μ.prod (volume : Measure I)).map (fun w =>
      toProperGHP (intermediateBrownianSphere R α hR hα w).toProper) =
        μ.map (fun w => toProperGHP (scaledUnitSphere Λ hΛ w)) := by
  intro P Λ hΛ hMarks
  let _ : MetricSpace CompactGHP := compactClassMetric
  let f : CompactGHP → ProperGHP := compactToProperClass ∘ compactGHPRescale Λ hΛ (Λ^4)
  have hf : Measurable f := measurable_compactToProperClass.comp
    (compact_ghp_rescale_lipschitz Λ hΛ (Λ^4)).continuous.measurable
  simp_rw [intermediateBrownianSphere_class_eq,scaledUnitSphere_class_eq]
  change (μ.prod (volume : Measure I)).map (f ∘ (fun w : LifetimeLabelPaths × I =>
      measuredUnitSphereAt w.1 w.2)) =
    μ.map (f ∘ (fun w => measuredUnitSphereAt w 0))
  have h0 : Measurable (fun w => measuredUnitSphereAt w 0) :=
    Measurable.of_uncurry_right (f := measuredUnitSphereAt) measurable_measuredUnitSphereAt
  rw [← Measure.map_map hf measurable_measuredUnitSphereAt,← Measure.map_map hf h0,
    measured_brownian_reroot_of_original_finite_mark_laws μ hMarks]

end WP.V5.Brownian
