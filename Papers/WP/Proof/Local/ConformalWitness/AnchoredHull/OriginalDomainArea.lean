import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FunnelCoreArea
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalDomainLift

/-! The exterior-area part of (X.5) downstairs on the original domain,
with the projection of the actual lifted convex hull subtracted. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1.CyclicMetric WP.V5.Stage1.QuotientH1

/-- A genuine subgroup inclusion transfers normalized H¹ on injective
Borel subsets. The upstairs fundamental-domain slice is pointwise. -/
theorem subgroup_inclusion_hausdorff_one_image
    (H Γ : Subgroup SL(2, ℝ)) [DiscreteTopology H] [IsCancelSMul H ℍ]
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hH : H ≤ Γ)
    (S : Set (OrbitSurface H)) (hS : MeasurableSet S)
    (hInject : InjOn (SubgroupLoops.inclusion H Γ hH) S) :
    (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
      (SubgroupLoops.inclusion H Γ hH '' S) =
      (Measure.hausdorffMeasure 1 : Measure (OrbitSurface H)) S := by
  let D := OrbitSurface.projection H ⁻¹' S ∩ OrbitSurface.fundamentalDomain H
  have hD : MeasurableSet D := ((OrbitSurface.measurable_projection H) hS).inter
    (OrbitSurface.measurable_fundamentalDomain H)
  have hInjectH : InjOn (OrbitSurface.projection H) D :=
    (OrbitSurface.injOn_fundamentalDomain H).mono inter_subset_right
  have hInjectΓ : InjOn (OrbitSurface.projection Γ) D := fun _ hz _ hv he =>
    hInjectH hz hv (hInject hz.1 hv.1 (by rwa [SubgroupLoops.inclusion_projection,
      SubgroupLoops.inclusion_projection]))
  have hDH : OrbitSurface.projection H '' D = S :=
    projection_fundamentalDomain_preimage_image H S
  have hDΓ : OrbitSurface.projection Γ '' D = SubgroupLoops.inclusion H Γ hH '' S := by
    rw [← hDH, image_image]
    rfl
  rw [← hDΓ, projection_hausdorff_one_image Γ D hD hInjectΓ,
    ← projection_hausdorff_one_image H D hD hInjectH, hDH]

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (Ω : Set (OrbitSurface Γ)) (x : ℍ)
local notation "H" => componentGroup Γ Ω x
local notation "W" => connectedComponentIn (OrbitSurface.projection Γ ⁻¹' Ω) x
local notation "A" => OrbitSurface.projection H '' W
local notation "p" => SubgroupLoops.inclusion H Γ (componentGroup_le Γ Ω x)
local instance : DiscreteTopology H := SubgroupLoops.discrete_of_le _ Γ (componentGroup_le Γ Ω x)
local instance : IsCancelSMul H ℍ := SubgroupLoops.free_of_le _ Γ (componentGroup_le Γ Ω x)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem original_domain_lift_frontier_preimage :
    OrbitSurface.projection H ⁻¹' frontier A = frontier W := by
  rw [(OrbitSurface.isOpenQuotientMap_projection H).isOpenMap.preimage_frontier_eq_frontier_preimage
    (OrbitSurface.continuous_projection H)]
  rw [show A = imageDomain H W from rfl, preimage_imageDomain H W (componentGroup_invariant Γ Ω x)]

/-- The lifted frontier costs at most the physical frontier of the
original domain, through the actual subgroup covering projection. -/
theorem original_domain_lift_frontier_le
    (hΩ : IsOpen Ω)
    (hNear : ∀ q ∈ frontier Ω, ∀ V₀ ∈ 𝓝 q, ∃ V ∈ 𝓝 q, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V)) :
    (Measure.hausdorffMeasure 1 : Measure (OrbitSurface H)) (frontier A) ≤
      (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ)) (frontier Ω) := by
  have hf : OrbitSurface.projection H ⁻¹' frontier A = frontier W :=
    original_domain_lift_frontier_preimage Γ Ω x
  have hI : InjOn p (frontier A) := by
    intro y hy z hz hEq
    obtain ⟨a, rfl⟩ := OrbitSurface.projection_surjective H y
    obtain ⟨b, rfl⟩ := OrbitSurface.projection_surjective H z
    rw [SubgroupLoops.inclusion_projection, SubgroupLoops.inclusion_projection] at hEq
    exact original_domain_upstairs_frontier_fibres Γ Ω hΩ hNear x a (hf ▸ hy) b (hf ▸ hz) hEq
  have hSub : p '' frontier A ⊆ frontier Ω := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := OrbitSurface.projection_surjective H y
    rw [SubgroupLoops.inclusion_projection]
    exact original_domain_upstairs_frontier_subset Γ Ω hΩ x (hf ▸ hy)
  rw [← subgroup_inclusion_hausdorff_one_image H Γ (componentGroup_le Γ Ω x)
    (frontier A) isClosed_frontier.measurableSet hI]
  exact measure_mono hSub

/-- The original precompact domain pays only its own perimeter for the
part outside the projected hull. The lift and both physical measure
comparisons come from the actual stabilizer of the domain's original lift. -/
theorem actual_original_domain_exterior_area_le_original_frontier [PathConnectedSpace Ω]
    (hΩ : IsOpen Ω) (hx : OrbitSurface.projection Γ x ∈ Ω)
    (hNear : ∀ q ∈ frontier Ω, ∀ V₀ ∈ 𝓝 q, ∃ V ∈ 𝓝 q, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V))
    (hFinite : OrbitSurface.area Γ Ω ≠ ⊤)
    (hLocal : ∀ K : Set ℍ, IsCompact K → (Measure.hausdorffMeasure 1 : Measure ℍ)
      (frontier (OrbitSurface.projection Γ ⁻¹' Ω) ∩ K) < ⊤)
    (C : Set ℍ) (hInv : Invariant H C) (hc : IsClosed C)
    (hConv : GeodesicallyConvex C) (hGeo : LocallyGeodesicBoundary C)
    (hB : IsCompact (boundary H C)) (o : ℍ) (ho : o ∈ interior C) :
    OrbitSurface.area Γ (Ω \ (p '' imageDomain H C)) ≤
      (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ)) (frontier Ω) := by
  let Y := imageDomain H C
  have hMeasA : MeasurableSet A := component_quotient_image_measurableSet Γ Ω hΩ.measurableSet x hx
  have hMeasY : MeasurableSet Y := (imageDomain_closed H C hInv hc).measurableSet
  have hFinA : OrbitSurface.area H A ≠ ⊤ := by
    rw [component_area_eq_region Γ Ω hΩ.measurableSet x hx]
    exact hFinite
  have hLiftLocal (K : Set ℍ) (hK : IsCompact K) :
      (Measure.hausdorffMeasure 1 : Measure ℍ) (frontier (OrbitSurface.projection H ⁻¹' A) ∩ K) < ⊤ := by
    rw [show A = imageDomain H W from rfl, preimage_imageDomain H W (componentGroup_invariant Γ Ω x)]
    have hF := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap.preimage_frontier_eq_frontier_preimage
      (OrbitSurface.continuous_projection Γ) Ω
    have hm := original_domain_upstairs_frontier_subset Γ Ω hΩ x
    rw [hF] at hm
    exact (measure_mono (inter_subset_inter_left K hm)).trans_lt (hLocal K hK)
  have hImage : p '' A = Ω := inclusion_image_component_eq_region Γ Ω x hx
  have hSub : Ω \ p '' Y ⊆ p '' (A \ Y) := by
    rintro q ⟨hq, hqY⟩
    obtain ⟨v, hv, rfl⟩ := hImage.symm ▸ hq
    exact ⟨v, ⟨hv, fun hvY => hqY (mem_image_of_mem _ hvY)⟩, rfl⟩
  calc
    OrbitSurface.area Γ (Ω \ p '' Y) ≤ OrbitSurface.area Γ (p '' (A \ Y)) := measure_mono hSub
    _ = OrbitSurface.area H (A \ Y) :=
      inclusion_component_area_image Γ Ω x _ (hMeasA.diff hMeasY) sdiff_subset
    _ ≤ (Measure.hausdorffMeasure 1 : Measure (OrbitSurface H)) (frontier A) :=
      actual_core_exterior_area_le_original_frontier H C hInv hc hConv hGeo hB o ho
        A hMeasA hFinA hLiftLocal
    _ ≤ _ := original_domain_lift_frontier_le Γ Ω x hΩ hNear

end WP.V5.Local.ConformalWitness.AnchoredHull
