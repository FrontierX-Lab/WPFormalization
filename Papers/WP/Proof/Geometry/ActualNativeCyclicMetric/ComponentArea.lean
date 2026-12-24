import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ComponentRegion
import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.LocalMetric

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Stage1.CyclicMetric
open Set _root_.Topology MeasureTheory WP.Geometry.HyperbolicModel

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The canonical subgroup inclusion preserves EXACT original quotient
area on each Borel subset of the actual component image. Whole quotient
finite area, a desired model area and global metric isometry are not assumed. -/
theorem inclusion_component_area_image (U : Set (OrbitSurface Γ)) (x : ℍ)
    (A : Set (OrbitSurface (componentGroup Γ U x))) (hA : MeasurableSet A)
    (hAV : A ⊆ OrbitSurface.projection (componentGroup Γ U x) ''
      connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x) :
    letI : DiscreteTopology (componentGroup Γ U x) :=
      SubgroupLoops.discrete_of_le _ Γ (componentGroup_le Γ U x)
    letI : IsCancelSMul (componentGroup Γ U x) ℍ :=
      SubgroupLoops.free_of_le _ Γ (componentGroup_le Γ U x)
    OrbitSurface.area Γ (SubgroupLoops.inclusion (componentGroup Γ U x) Γ (componentGroup_le Γ U x) '' A) =
      OrbitSurface.area (componentGroup Γ U x) A := by
  let H := componentGroup Γ U x
  let V := connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ (componentGroup_le Γ U x)
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ (componentGroup_le Γ U x)
  let D := OrbitSurface.projection H ⁻¹' A ∩ OrbitSurface.fundamentalDomain H
  have hD : MeasurableSet D := ((OrbitSurface.measurable_projection H) hA).inter
    (OrbitSurface.measurable_fundamentalDomain H)
  have hDV : D ⊆ V := by
    intro p hp
    rw [←ConvexDomain.preimage_imageDomain H V (componentGroup_invariant Γ U x)]
    exact hAV hp.1
  have hinj : Set.InjOn (OrbitSurface.projection Γ) D := by
    intro p hp q hq hpq
    apply OrbitSurface.injOn_fundamentalDomain H hp.2 hq.2
    exact (component_projection_eq_iff Γ U x p q (hDV hp) (hDV hq)).mpr hpq
  have him : OrbitSurface.projection Γ '' D = SubgroupLoops.inclusion H Γ (componentGroup_le Γ U x) '' A := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨_,hq.1,SubgroupLoops.inclusion_projection H Γ (componentGroup_le Γ U x) q⟩
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨w,hw,he⟩ := (show q ∈ OrbitSurface.projection H '' OrbitSurface.fundamentalDomain H by
        rw [OrbitSurface.image_fundamentalDomain];exact mem_univ q)
      refine ⟨w,⟨?_,hw⟩,?_⟩
      · change OrbitSurface.projection H w ∈ A
        rwa [he]
      · rw [←he,SubgroupLoops.inclusion_projection]
  rw [OrbitSurface.area_apply H hA,←him,OrbitSurface.area_image Γ hD hinj]

/-- The entire actual subregion area is the area of its TRUE component
image in the actual complete stabilizer quotient. All measurability and
surjectivity required here are derived, including half-closed regions. -/
theorem component_area_eq_region (U : Set (OrbitSurface Γ)) [PathConnectedSpace U]
    (hU : MeasurableSet U) (x : ℍ) (hx : OrbitSurface.projection Γ x ∈ U) :
    letI : DiscreteTopology (componentGroup Γ U x) :=
      SubgroupLoops.discrete_of_le _ Γ (componentGroup_le Γ U x)
    letI : IsCancelSMul (componentGroup Γ U x) ℍ :=
      SubgroupLoops.free_of_le _ Γ (componentGroup_le Γ U x)
    OrbitSurface.area (componentGroup Γ U x)
      (OrbitSurface.projection (componentGroup Γ U x) ''
        connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x) = OrbitSurface.area Γ U := by
  rw [←inclusion_component_area_image Γ U x _ (component_quotient_image_measurableSet Γ U hU x hx) subset_rfl,
    inclusion_image_component_eq_region Γ U x hx]

end WP.V5.Stage1.CyclicMetric
