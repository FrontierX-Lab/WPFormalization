import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassLocalArea
import Papers.WP.Proof.Geometry.ActualFilledWeightArea.OldCoordinates

/-! The actual weighted area of an arbitrary filled original surface is
exactly the old physical area with its original smooth cap/collar density.
The added cusp centers carry no atoms. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Manifold

namespace WP.V5.Spectral.ActualFilledNormal
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightArea WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.CuspRelative WP.V5.Geometry.ConformalNormal

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local instance classOldAreaMeasurable : MeasurableSpace (FilledPoint Γ) := borel _
local instance classOldAreaBorel : BorelSpace (FilledPoint Γ) := ⟨rfl⟩

def groupOldDensity (x : OrbitSurface Γ) : ℝ≥0∞ :=
  ENNReal.ofReal (groupModifiedOldFactor Γ x)

theorem measurable_groupOldDensity : Measurable (groupOldDensity Γ) :=
  (groupModifiedOldFactor_smooth Γ).continuous.measurable.ennreal_ofReal

/-- The original hyperbolic area, altered by the actual old tensor with
its literal cap plus collar multiplier. -/
def groupModifiedOldMeasure : Measure (OrbitSurface Γ) :=
  (OrbitSurface.area Γ).withDensity (groupOldDensity Γ)

private theorem group_modified_old_chart_measurePreserving (p : OrbitSurface Γ) :
    MeasurePreserving (fun z : ℂ => OrbitSurface.projection Γ (UpperHalfPlane.ofComplex z))
      (((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (groupOldWeight Γ z))).restrict
        (chartAt ℂ p).target)
      ((groupModifiedOldMeasure Γ).restrict (chartAt ℂ p).source) := by
  let f : ℂ → OrbitSurface Γ := fun z => OrbitSurface.projection Γ (UpperHalfPlane.ofComplex z)
  let w := groupOldDensity Γ
  have hf : Measurable f := (OrbitSurface.measurable_projection Γ).comp original_ofComplex_measurable
  have hw : Measurable w := measurable_groupOldDensity Γ
  have heq : (volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (groupOldWeight Γ z)) =
      ((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (1/z.im^2))).withDensity (w ∘ f) := by
    rw [← withDensity_mul _ (by fun_prop) (hw.comp hf)]
    apply withDensity_congr_ae
    filter_upwards with z
    change ENNReal.ofReal (groupOldWeight Γ z) = ENNReal.ofReal (1/z.im^2) *
      ENNReal.ofReal (groupModifiedOldFactor Γ (f z))
    rw [← ENNReal.ofReal_mul (show (0:ℝ) ≤ 1/z.im^2 by positivity)]
    apply congrArg ENNReal.ofReal
    change groupModifiedOldFactor Γ (f z) / z.im^2 = (1/z.im^2) * groupModifiedOldFactor Γ (f z)
    ring
  refine ⟨hf,?_⟩
  rw [heq,restrict_withDensity (chartAt ℂ p).open_target.measurableSet,map_density_comp _ f hf w hw,
    (original_old_chart_measurePreserving Γ p).map_eq,
    ← restrict_withDensity (chartAt ℂ p).open_source.measurableSet]
  rfl

private theorem group_old_filled_chart_measurePreserving (p : OrbitSurface Γ) :
    MeasurePreserving (oldFilledChart Γ p).symm
      (((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (groupOldWeight Γ z))).restrict
        (oldFilledChart Γ p).target)
      (((groupModifiedOldMeasure Γ).map (oldPoint Γ)).restrict (oldFilledChart Γ p).source) := by
  let f : ℂ → OrbitSurface Γ := fun z => OrbitSurface.projection Γ (UpperHalfPlane.ofComplex z)
  have hf : Measurable f := (OrbitSurface.measurable_projection Γ).comp original_ofComplex_measurable
  have ho := (continuous_oldPoint Γ).measurable
  have hfun : ((oldFilledChart Γ p).symm : ℂ → FilledPoint Γ) = oldPoint Γ ∘ f := by
    funext z
    rw [oldFilledChart_symm_apply,oldChart_inverse]
    rfl
  have hpre : oldPoint Γ ⁻¹' (oldFilledChart Γ p).source = (chartAt ℂ p).source := by
    ext q
    exact oldPoint_mem_oldChart_source Γ p q
  refine ⟨by rw [hfun]; exact ho.comp hf,?_⟩
  rw [hfun,oldFilledChart_target,← Measure.map_map ho hf,
    (group_modified_old_chart_measurePreserving Γ p).map_eq,
    Measure.restrict_map ho (oldFilledChart Γ p).open_source.measurableSet,hpre]

private theorem group_area_restrict_old_chart (p : OrbitSurface Γ) :
    (areaMeasure (groupActualWeight Γ)).restrict (oldFilledChart Γ p).source =
      ((groupModifiedOldMeasure Γ).map (oldPoint Γ)).restrict (oldFilledChart Γ p).source := by
  let e := oldFilledChart Γ p
  let μ : Measure ℂ := volume.withDensity (fun z => ENNReal.ofReal (groupOldWeight Γ z))
  have hM := group_old_filled_chart_measurePreserving Γ p
  apply Measure.ext
  intro S hS
  rw [Measure.restrict_apply hS]
  have h := group_area_apply_chart Γ (oldPoint Γ p) (hS.inter e.open_source.measurableSet)
    (inter_subset_right : S ∩ e.source ⊆ e.source)
  change areaMeasure (groupActualWeight Γ) (S ∩ e.source) = μ (e '' (S ∩ e.source)) at h
  rw [h,← hM.map_eq,Measure.map_apply hM.measurable hS,
    Measure.restrict_apply (hM.measurable hS)]
  congr 1
  ext z
  constructor
  · rintro ⟨x,⟨hx,hxE⟩,rfl⟩
    exact ⟨by rw [mem_preimage,e.left_inv hxE]; exact hx,e.map_source hxE⟩
  · rintro ⟨hzS,hz⟩
    exact ⟨e.symm z,⟨hzS,e.map_target hz⟩,e.right_inv hz⟩

private theorem group_area_comap_old :
    Measure.comap (oldPoint Γ) (areaMeasure (groupActualWeight Γ)) =
      groupModifiedOldMeasure Γ := by
  let F (p : OrbitSurface Γ) := (chartAt ℂ p).source
  have hCover : (univ : Set (OrbitSurface Γ)) ⊆ ⋃ p, F p :=
    fun p _ => mem_iUnion.mpr ⟨p,mem_chart_source ℂ p⟩
  obtain ⟨J,hJ,hCov⟩ := (isLindelof_univ : IsLindelof (univ : Set (OrbitSurface Γ))).elim_countable_subcover
    F (fun p => (chartAt ℂ p).open_source) hCover
  let : Countable J := hJ.to_subtype
  have hUnion : (⋃ p : J, F p.val) = univ := by
    apply eq_univ_of_forall
    intro u
    obtain ⟨p,hp,hu⟩ := mem_iUnion₂.mp (hCov (mem_univ u))
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hu⟩
  apply Measure.ext_of_iUnion_eq_univ hUnion
  intro i
  let p := i.val
  let e := oldFilledChart Γ p
  have hEmb := (oldPoint_isOpenEmbedding Γ).measurableEmbedding
  apply Measure.ext
  intro S hS
  rw [Measure.restrict_apply hS,Measure.restrict_apply hS,hEmb.comap_apply]
  let T := oldPoint Γ '' (S ∩ F p)
  have hT : MeasurableSet T := hEmb.measurableSet_image.mpr (hS.inter (chartAt ℂ p).open_source.measurableSet)
  have hSub : T ⊆ e.source := by
    rintro _ ⟨x,hx,rfl⟩
    exact (oldPoint_mem_oldChart_source Γ p x).mpr hx.2
  have hEq := congrArg (fun μ : Measure (FilledPoint Γ) => μ T) (group_area_restrict_old_chart Γ p)
  rw [Measure.restrict_apply hT,Measure.restrict_apply hT,inter_eq_left.mpr hSub,
    hEmb.map_apply,show oldPoint Γ ⁻¹' T = S ∩ F p from hEmb.injective.preimage_image _] at hEq
  exact hEq

/-- Each original added point has zero area under the genuine metric area. -/
theorem group_new_point_area_zero (c : ParabolicCuspClass Γ) :
    areaMeasure (groupActualWeight Γ) {newPoint Γ c} = 0 := by
  let p := newPoint Γ c
  rw [group_area_apply_chart Γ p (measurableSet_singleton p)
      (singleton_subset_iff.mpr (mem_chart_source ℂ p)),image_singleton,
    withDensity_apply _ (measurableSet_singleton _)]
  have hNull : (volume : Measure ℂ) {chartAt ℂ p p} = 0 := measure_singleton _
  exact setLIntegral_measure_zero _ _ hNull

/-- Whole modified area is the actual density change of original old area,
including on infinite old sources, since their countable filling is null. -/
theorem group_area_eq_map_modifiedOld :
    areaMeasure (groupActualWeight Γ) = (groupModifiedOldMeasure Γ).map (oldPoint Γ) := by
  have hEmb := (oldPoint_isOpenEmbedding Γ).measurableEmbedding
  rw [← group_area_comap_old Γ,hEmb.map_comap]
  symm
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  have hComplement : (range (oldPoint Γ))ᶜ = ⋃ c : ParabolicCuspClass Γ, {newPoint Γ c} := by
    ext x
    constructor
    · intro hx
      cases x with
      | inl u => exact (hx ⟨u,rfl⟩).elim
      | inr c => exact mem_iUnion.mpr ⟨c,rfl⟩
    · intro hx hxR
      obtain ⟨c,hc⟩ := mem_iUnion.mp hx
      obtain ⟨u,hu⟩ := hxR
      have h : oldPoint Γ u = newPoint Γ c := hu.trans hc
      cases h
  change areaMeasure (groupActualWeight Γ) (range (oldPoint Γ))ᶜ = 0
  rw [hComplement]
  let : Countable (ParabolicCuspClass Γ) := countable_original_cusp_classes Γ
  exact measure_iUnion_null (group_new_point_area_zero Γ)

end WP.V5.Spectral.ActualFilledNormal
