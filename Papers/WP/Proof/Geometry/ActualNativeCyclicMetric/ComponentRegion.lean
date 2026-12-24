import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ComponentGroup

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Stage1.CyclicMetric
open Set _root_.Topology MeasureTheory WP.Geometry.HyperbolicModel

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A genuine connected lift component covers every point of the SAME
path-connected subregion; the lift is constructed, not an interface field. -/
theorem component_image_eq_region (U : Set (OrbitSurface Γ)) [PathConnectedSpace U]
    (x : ℍ) (hx : OrbitSurface.projection Γ x ∈ U) :
    OrbitSurface.projection Γ '' connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x = U := by
  apply Subset.antisymm
  · rintro q ⟨p,hp,rfl⟩
    exact connectedComponentIn_subset (OrbitSurface.projection Γ ⁻¹' U) x hp
  · intro q hq
    let p := PathConnectedSpace.somePath (⟨OrbitSurface.projection Γ x,hx⟩ : U) ⟨q,hq⟩
    let f : C(unitInterval,OrbitSurface Γ) :=
      (⟨Subtype.val,continuous_subtype_val⟩ : C(U,OrbitSurface Γ)).comp p.toContinuousMap
    obtain ⟨F,hF,hF0⟩ := (OrbitSurface.projection_isCoveringMap Γ).exists_path_lifts f x
      (congrArg Subtype.val p.source)
    let P : Path x (F 1) := {toFun := F,continuous_toFun := F.continuous,source' := hF0,target' := rfl}
    have hpU (t : unitInterval) : P t ∈ OrbitSurface.projection Γ ⁻¹' U := by
      change OrbitSurface.projection Γ (F t) ∈ U
      have ht : OrbitSurface.projection Γ (F t) = (p t).val := congrFun hF t
      exact ht.symm ▸ (p t).property
    refine ⟨F 1,?_,(congrFun hF 1).trans (congrArg Subtype.val p.target)⟩
    exact ((isConnected_range P.continuous).isPreconnected.subset_connectedComponentIn
      (show x ∈ Set.range P from ⟨0,P.source⟩) (Set.range_subset_iff.mpr hpU)) ⟨1,P.target⟩

/-- The original subgroup-inclusion map, with its original pointwise
projection triangle, covers EXACTLY the original subregion. -/
theorem inclusion_image_component_eq_region (U : Set (OrbitSurface Γ)) [PathConnectedSpace U]
    (x : ℍ) (hx : OrbitSurface.projection Γ x ∈ U) :
    SubgroupLoops.inclusion (componentGroup Γ U x) Γ (componentGroup_le Γ U x) ''
      (OrbitSurface.projection (componentGroup Γ U x) ''
        connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x) = U := by
  rw [image_image]
  exact component_image_eq_region Γ U x hx

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Actual preimage components of a Borel subregion are Borel. This holds
also for the half-closed physical-boundary cylinder. -/
theorem component_measurableSet (U : Set (OrbitSurface Γ)) (hU : MeasurableSet U)
    (x : ℍ) (hx : OrbitSurface.projection Γ x ∈ U) :
    MeasurableSet (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x) := by
  rw [connectedComponentIn_eq_image (show x ∈ OrbitSurface.projection Γ ⁻¹' U from hx)]
  exact MeasurableSet.subtype_image ((OrbitSurface.measurable_projection Γ) hU)
    isClosed_connectedComponent.measurableSet

/-- The actual component image in its COMPLETE subgroup quotient is a
Borel subset. Only its representative fundamental-domain slice is made
injective; the entire quotient map is not asserted injective. -/
theorem component_quotient_image_measurableSet (U : Set (OrbitSurface Γ)) (hU : MeasurableSet U)
    (x : ℍ) (hx : OrbitSurface.projection Γ x ∈ U) :
    MeasurableSet (OrbitSurface.projection (componentGroup Γ U x) ''
      connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x) := by
  let H := componentGroup Γ U x
  let V := connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ (componentGroup_le Γ U x)
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ (componentGroup_le Γ U x)
  have he : OrbitSurface.projection H '' (V ∩ OrbitSurface.fundamentalDomain H) =
      OrbitSurface.projection H '' V := by
    apply Subset.antisymm (image_mono inter_subset_left)
    rintro q ⟨p,hp,rfl⟩
    obtain ⟨w,hw,he⟩ := (show OrbitSurface.projection H p ∈
      OrbitSurface.projection H '' OrbitSurface.fundamentalDomain H by
        rw [OrbitSurface.image_fundamentalDomain];exact mem_univ _)
    refine ⟨w,⟨?_,hw⟩,he⟩
    have hpre := ConvexDomain.preimage_imageDomain H V (componentGroup_invariant Γ U x)
    rw [←hpre]
    change OrbitSurface.projection H w ∈ ConvexDomain.imageDomain H V
    rw [he]
    exact ⟨p,hp,rfl⟩
  rw [←he]
  exact ((component_measurableSet Γ U hU x hx).inter
    (OrbitSurface.measurable_fundamentalDomain H)).image_of_continuousOn_injOn
      (OrbitSurface.continuous_projection H).continuousOn
      ((OrbitSurface.injOn_fundamentalDomain H).mono inter_subset_right)

end WP.V5.Stage1.CyclicMetric
