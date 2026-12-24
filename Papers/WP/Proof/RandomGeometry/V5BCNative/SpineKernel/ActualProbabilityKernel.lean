import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineKernel.JointMeasurability
import Mathlib.Probability.Kernel.Invariance

/-! The UNIQUE actual angle-transition probability kernel on the existing
SpineType, obtained only by reindexing its original real-valued measure. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.SpineKernel
open Set MeasureTheory ProbabilityTheory
open WP.V5.Brownian.StationaryAnalytic

lemma transition_restrict_self (θ:SpineType) :
    (spineTransitionMeasure θ).restrict (Ico 0 Real.pi)=spineTransitionMeasure θ := by
  rw [spineTransitionMeasure,restrict_withDensity measurableSet_Ico,
    Measure.restrict_restrict measurableSet_Ico,inter_self]

lemma stationary_restrict_self :
    stationaryTypeMeasure.restrict (Ico 0 Real.pi)=stationaryTypeMeasure := by
  rw [stationaryTypeMeasure,restrict_withDensity measurableSet_Ico,
    Measure.restrict_restrict measurableSet_Ico,inter_self]

noncomputable def actualSpineKernel : Kernel SpineType SpineType where
  toFun θ:=(spineTransitionMeasure θ).comap (Subtype.val:SpineType→ℝ)
  measurable':=by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp only [comap_subtype_coe_apply measurableSet_Ico]
    exact (Measure.measurable_coe ((MeasurableEmbedding.subtype_coe measurableSet_Ico).measurableSet_image.mpr hA)).comp
      measurable_spineTransitionMeasure

lemma actualSpineKernel_apply (θ:SpineType) :
    actualSpineKernel θ=(spineTransitionMeasure θ).comap (Subtype.val:SpineType→ℝ) := rfl

lemma actualSpineKernel_apply_set (θ:SpineType) (A:Set SpineType) :
    actualSpineKernel θ A=spineTransitionMeasure θ ((Subtype.val:SpineType→ℝ) '' A) :=
  comap_subtype_coe_apply measurableSet_Ico _ A

lemma actualSpineKernel_map (θ:SpineType) :
    (actualSpineKernel θ).map (Subtype.val:SpineType→ℝ)=spineTransitionMeasure θ := by
  rw [actualSpineKernel_apply,map_comap_subtype_coe measurableSet_Ico,transition_restrict_self]

instance actualSpineKernel_markov : IsMarkovKernel actualSpineKernel where
  isProbabilityMeasure θ:=by
    let :=spine_density_probabilities_proved.2 θ
    constructor
    rw [actualSpineKernel_apply_set,image_univ,Subtype.range_coe]
    have he:=congrArg (fun μ:Measure ℝ=>μ univ) (transition_restrict_self θ)
    rw [Measure.restrict_apply_univ,measure_univ] at he
    exact he

noncomputable def actualStationaryMeasure : Measure SpineType:=
  stationaryTypeMeasure.comap (Subtype.val:SpineType→ℝ)

lemma actualStationaryMeasure_apply (A:Set SpineType) :
    actualStationaryMeasure A=stationaryTypeMeasure ((Subtype.val:SpineType→ℝ) '' A) :=
  comap_subtype_coe_apply measurableSet_Ico _ A

lemma actualStationaryMeasure_map :
    actualStationaryMeasure.map (Subtype.val:SpineType→ℝ)=stationaryTypeMeasure := by
  rw [actualStationaryMeasure,map_comap_subtype_coe measurableSet_Ico,stationary_restrict_self]

instance actualStationaryMeasure_probability : IsProbabilityMeasure actualStationaryMeasure := by
  let :=spine_density_probabilities_proved.1
  constructor
  rw [actualStationaryMeasure_apply,image_univ,Subtype.range_coe]
  have he:=congrArg (fun μ:Measure ℝ=>μ univ) stationary_restrict_self
  rw [Measure.restrict_apply_univ,measure_univ] at he
  exact he

lemma actualSpineKernel_unique (κ:Kernel SpineType SpineType)
    (hκ:∀θ:SpineType,(κ θ).map (Subtype.val:SpineType→ℝ)=spineTransitionMeasure θ) :
    κ=actualSpineKernel := by
  apply Kernel.ext
  intro θ
  apply (MeasurableEmbedding.subtype_coe measurableSet_Ico).map_injective
  rw [hκ,actualSpineKernel_map]

end WP.V5.Brownian.SpineKernel
