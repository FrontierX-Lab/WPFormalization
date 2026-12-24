import Papers.WP.Proof.Local.RetainedChildPortmanteau
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourHeight
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourCodingScale
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalLifetimeRerootWeak

/-! Recode the retained contour in the original time and height convention.
The extension out of the unit interval is the one used by the radial bridge. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology unitInterval NNReal

namespace WP.V5.Brownian.BC.SelectedChildJoint
open Common VertexRoot StarFactor WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot

local instance : MeasurableSpace C(I, ℝ) := borel _
local instance : BorelSpace C(I, ℝ) := ⟨rfl⟩

def physicalScale (e : C(ℝ, ℝ)) : C(I, ℝ) :=
  originalBCContourHeightScale • e.comp ⟨Subtype.val, continuous_subtype_val⟩

def radialScale (e : C(I, ℝ)) : C(ℝ, ℝ) :=
  extendDurationPath zero_le_one (originalBCContourHeightScale⁻¹ • e)

theorem continuous_physicalScale : Continuous physicalScale :=
  (continuous_const_smul _).comp (ContinuousMap.continuous_precomp _)

theorem continuous_radialScale : Continuous radialScale :=
  continuous_extendPhysicalUnitContour.comp (continuous_const_smul _)

theorem radialScale_bridge (B : Fin 3 → C(ℝ≥0, ℝ)) :
    radialScale (physicalScale (excursionRadialBridge B)) = excursionRadialBridge B := by
  rw [radialScale,physicalScale,inv_smul_smul₀ originalBCContourHeightScale_pos.ne']
  ext t
  change excursionRadialBridge B (projIcc 0 1 zero_le_one t) = _
  rw [excursionRadialBridge_apply_of_mem B (projIcc 0 1 zero_le_one t).property]
  rfl

theorem map_radialScale_law :
    (normalizedExcursionRadialBridgeLaw.map physicalScale).map radialScale =
      normalizedExcursionRadialBridgeLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map continuous_radialScale.measurable continuous_physicalScale.measurable]
  unfold normalizedExcursionRadialBridgeLaw
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_radialScale.comp continuous_physicalScale).measurable
    measurable_excursionRadialBridge]
  exact congrArg (fun f => Measure.map f _) (funext radialScale_bridge)

def childHeights (k : ℕ) : ProbabilityMeasure C(I, ℝ) :=
  markedReadProbability finiteNormalizedContourHeight 0 k

theorem childHeights_radial_limit
    (h : Tendsto (leafProbability finiteNormalizedContourHeight) atTop
      (𝓝 (normalizedExcursionRadialBridgeLaw.map physicalScale))) :
    Tendsto (fun k => (childHeights k).map radialScale) atTop
      (𝓝 normalizedExcursionRadialBridgeLaw) := by
  have hv := markedRead_tendsto _ measurable_finiteNormalizedContourHeight 0 _ h
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hv
    continuous_radialScale
  rw [map_radialScale_law] at hm
  exact hm

/-- The recorded lifetime, using the zero path precisely at the cemetery mark. -/
def recordedHeight (k : ℕ) (d : FiniteForestSeed) : C(I, ℝ) :=
  markedRead finiteNormalizedContourHeight 0 (jointCode (k + 2) d)

theorem measurable_recordedHeight (k : ℕ) : Measurable (recordedHeight k) :=
  (measurable_markedRead measurable_finiteNormalizedContourHeight _).comp
    (measurable_jointCode _)

theorem childHeights_map (k : ℕ) :
    (childHeights k).toMeasure =
      (finiteConditionedForestLaw (k + 2)).map (recordedHeight k) := by
  change ((finiteConditionedForestLaw _).map (jointCode (k + 2))).map
    (markedRead finiteNormalizedContourHeight 0) = _
  rw [Measure.map_map (measurable_markedRead measurable_finiteNormalizedContourHeight _)
    (measurable_jointCode _)]
  rfl

theorem markedForest_prob (k : ℕ) :
    IsProbabilityMeasure (finiteConditionedForestLaw (k + 2)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_jointCode (k + 2)).aemeasurable).mp
    (recorded_prob k)

def physicalReroot (r : I) (f : C(I, ℝ)) : C(I, ℝ) :=
  physicalScale (recodeUnitContourLifetime r (radialScale f))

theorem measurable_physicalReroot :
    Measurable (fun z : I × C(I, ℝ) => physicalReroot z.1 z.2) :=
  continuous_physicalScale.measurable.comp (measurable_recodeUnitContourLifetime_joint.comp
    (measurable_fst.prodMk (continuous_radialScale.measurable.comp measurable_snd)))

def markedForest (k : ℕ) : ProbabilityMeasure FiniteForestSeed :=
  ⟨finiteConditionedForestLaw (k + 2),markedForest_prob k⟩

private lemma sfProb {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α) :
    SFinite P.toMeasure := inferInstance

theorem physicalReroot_map (μ : ProbabilityMeasure I) (k : ℕ) :
    (μ.prod (markedForest k)).map
      (fun z => physicalReroot z.1 (recordedHeight k z.2)) =
    ((μ.prod ((childHeights k).map radialScale)).map
      (fun z => recodeUnitContourLifetime z.1 z.2)).map physicalScale := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
  rw [childHeights_map,Measure.map_map continuous_radialScale.measurable
    (measurable_recordedHeight k)]
  let _ := sfProb (markedForest k)
  have he := Measure.map_prod_map μ.toMeasure (markedForest k).toMeasure
    measurable_id (continuous_radialScale.measurable.comp (measurable_recordedHeight k))
  rw [Measure.map_id] at he
  change _ = Measure.map _ (Measure.map _ (μ.toMeasure.prod ((markedForest k).toMeasure.map _)))
  rw [he, Measure.map_map measurable_recodeUnitContourLifetime_joint
    (measurable_id.prodMap (continuous_radialScale.measurable.comp (measurable_recordedHeight k))),
    Measure.map_map continuous_physicalScale.measurable
      (measurable_recodeUnitContourLifetime_joint.comp
        (measurable_id.prodMap
          (continuous_radialScale.measurable.comp (measurable_recordedHeight k))))]
  rfl

/-- Every independent physical phase law gives the same normalized limit. -/
theorem markedForest_reroot_tendsto (μ : ProbabilityMeasure I)
    (h : Tendsto (leafProbability finiteNormalizedContourHeight) atTop
      (𝓝 (normalizedExcursionRadialBridgeLaw.map physicalScale)))
    (hRoot : ∀ t, radialScale (finiteNormalizedContourHeight t) ∈ rootedUnitContourLifetimes) :
    Tendsto (fun k => (μ.prod (markedForest k)).map
      (fun z => physicalReroot z.1 (recordedHeight k z.2)))
      atTop (𝓝 (normalizedExcursionRadialBridgeLaw.map physicalScale)) := by
  have hh := normalizedExcursionRadialBridgeLaw_independent_recode_weak μ _ ?_
    (childHeights_radial_limit h)
  · simp_rw [physicalReroot_map]
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hh
      continuous_physicalScale
  · intro k
    rw [ProbabilityMeasure.toMeasure_map,childHeights_map,
      Measure.map_map continuous_radialScale.measurable (measurable_recordedHeight k)]
    apply (ae_map_iff (continuous_radialScale.measurable.comp
      (measurable_recordedHeight k)).aemeasurable measurableSet_rootedUnitContourLifetimes).mpr
    apply Eventually.of_forall
    intro d
    simp only [Function.comp_apply,recordedHeight]
    rcases jointCode (k + 2) d with u | ⟨c,t⟩
    · change radialScale 0 ∈ rootedUnitContourLifetimes
      have hz : radialScale 0 = 0 := by ext; simp [radialScale,extendDurationPath]
      simp [hz,rootedUnitContourLifetimes]
    · exact hRoot t

end WP.V5.Brownian.BC.SelectedChildJoint
