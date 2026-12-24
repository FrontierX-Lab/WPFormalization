import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.CyclicFunnelArea
import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ComponentArea
import Papers.WP.Proof.Geometry.QuotientHausdorff.FundamentalDomain

/-! The strict per-funnel perimeter estimate transported through the actual
subgroup covering map. The physical boundary is measured where it lies in
the open funnel, so distinct funnels can later share the original budget. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel
open WP.V5.Stage1.CyclicMetric WP.V5.Stage1.QuotientH1

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The same Borel fundamental-domain slice used for the component area
identification also transports the actual H¹ measure exactly. -/
theorem inclusion_component_hausdorff_one_image (F : Set (OrbitSurface Γ)) (x : ℍ)
    (S : Set (OrbitSurface (componentGroup Γ F x))) (hS : MeasurableSet S)
    (hSF : S ⊆ OrbitSurface.projection (componentGroup Γ F x) ''
      connectedComponentIn (OrbitSurface.projection Γ ⁻¹' F) x) :
    letI : DiscreteTopology (componentGroup Γ F x) :=
      SubgroupLoops.discrete_of_le _ Γ (componentGroup_le Γ F x)
    letI : IsCancelSMul (componentGroup Γ F x) ℍ :=
      SubgroupLoops.free_of_le _ Γ (componentGroup_le Γ F x)
    (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
      (SubgroupLoops.inclusion (componentGroup Γ F x) Γ (componentGroup_le Γ F x) '' S) =
      (Measure.hausdorffMeasure 1 : Measure (OrbitSurface (componentGroup Γ F x))) S := by
  let H := componentGroup Γ F x
  let W := connectedComponentIn (OrbitSurface.projection Γ ⁻¹' F) x
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le _ Γ (componentGroup_le Γ F x)
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le _ Γ (componentGroup_le Γ F x)
  let D := OrbitSurface.projection H ⁻¹' S ∩ OrbitSurface.fundamentalDomain H
  let f := SubgroupLoops.inclusion H Γ (componentGroup_le Γ F x)
  have hD : MeasurableSet D := ((OrbitSurface.measurable_projection H) hS).inter
    (OrbitSurface.measurable_fundamentalDomain H)
  have hDW : D ⊆ W := by
    rintro z hz
    rw [← ConvexDomain.preimage_imageDomain H W (componentGroup_invariant Γ F x)]
    exact hSF hz.1
  have hInjectH : InjOn (OrbitSurface.projection H) D :=
    (OrbitSurface.injOn_fundamentalDomain H).mono inter_subset_right
  have hInjectΓ : InjOn (OrbitSurface.projection Γ) D := fun _ hz _ hv hEq =>
    hInjectH hz hv ((component_projection_eq_iff Γ F x _ _ (hDW hz) (hDW hv)).mpr hEq)
  have hImageH : OrbitSurface.projection H '' D = S :=
    projection_fundamentalDomain_preimage_image H S
  have hImageΓ : OrbitSurface.projection Γ '' D = f '' S := by
    rw [← hImageH, image_image]
    rfl
  rw [← hImageΓ, projection_hausdorff_one_image Γ D hD hInjectΓ,
    ← projection_hausdorff_one_image H D hD hInjectH, hImageH]

/-- Once the genuine wall and its component-group generator are identified,
the exterior part of the original domain has the literal area/frontier
bound in the original metric. No regularity at the intersections with
the wall is imposed. -/
theorem actual_funnel_component_area_le_original_frontier
    (F : Set (OrbitSurface Γ)) [PathConnectedSpace F] (x : ℍ)
    (hx : OrbitSurface.projection Γ x ∈ F)
    (g : SL(2, ℝ)) (hg : 2 < |Matrix.trace g.val|)
    (hH : componentGroup Γ F x = Subgroup.zpowers g) (sign : ℝ) (hs : sign ≠ 0)
    (hE : actualCyclicFunnel (componentGroup Γ F x) g hg hH sign =
      OrbitSurface.projection (componentGroup Γ F x) ''
        connectedComponentIn (OrbitSurface.projection Γ ⁻¹' F) x)
    (Ω : Set (OrbitSurface Γ)) (hΩ : MeasurableSet Ω)
    (hfinite : OrbitSurface.area Γ Ω ≠ ⊤)
    (hlocal : ∀ K : Set ℍ, IsCompact K → (Measure.hausdorffMeasure 1 : Measure ℍ)
      (frontier (OrbitSurface.projection Γ ⁻¹' Ω) ∩ K) < ⊤) :
    OrbitSurface.area Γ (Ω ∩ F) ≤
      (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ)) (frontier Ω ∩ F) := by
  let H := componentGroup Γ F x
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le _ Γ (componentGroup_le Γ F x)
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le _ Γ (componentGroup_le Γ F x)
  let f := SubgroupLoops.inclusion H Γ (componentGroup_le Γ F x)
  let O := f ⁻¹' Ω
  let E := actualCyclicFunnel H g hg hH sign
  have hOpen : IsOpen E := actualCyclicFunnel_isOpen H g hg hH sign
  have hEO : f '' E = F := by
    change f '' (actualCyclicFunnel H g hg hH sign) = F
    rw [hE]
    exact inclusion_image_component_eq_region Γ F x hx
  have hAO : f '' (O ∩ E) = Ω ∩ F := by
    change f '' (f ⁻¹' Ω ∩ E) = _
    rw [Set.image_preimage_inter, hEO]
  have hArea : OrbitSurface.area Γ (Ω ∩ F) = OrbitSurface.area H (O ∩ E) := by
    rw [← hAO]
    apply inclusion_component_area_image Γ F x
    · exact (f.continuous.measurable hΩ).inter hOpen.measurableSet
    · exact inter_subset_right.trans hE.subset
  have hFin : OrbitSurface.area H (O ∩ E) ≠ ⊤ := by
    rw [← hArea]
    exact ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hfinite)).ne
  have hPre : OrbitSurface.projection H ⁻¹' O = OrbitSurface.projection Γ ⁻¹' Ω := by
    ext z
    change f (OrbitSurface.projection H z) ∈ Ω ↔ OrbitSurface.projection Γ z ∈ Ω
    rw [SubgroupLoops.inclusion_projection]
  have hLocal (K : Set ℍ) (hK : IsCompact K) :
      (Measure.hausdorffMeasure 1 : Measure ℍ)
        (frontier (OrbitSurface.projection H ⁻¹' O) ∩ K) < ⊤ := by
    rw [hPre]
    exact hlocal K hK
  have hFron : f '' (frontier O ∩ E) ⊆ frontier Ω ∩ F := by
    rintro _ ⟨y, ⟨hy, hyE⟩, rfl⟩
    exact ⟨f.continuous.frontier_preimage_subset Ω hy, hEO ▸ mem_image_of_mem f hyE⟩
  calc
    OrbitSurface.area Γ (Ω ∩ F) = OrbitSurface.area H (O ∩ E) := hArea
    _ ≤ (Measure.hausdorffMeasure 1 : Measure (OrbitSurface H)) (frontier O ∩ E) :=
      actual_cyclic_funnel_area_le_original_frontier H g hg hH sign hs O
        (f.continuous.measurable hΩ) hFin hLocal
    _ = (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ)) (f '' (frontier O ∩ E)) :=
      (inclusion_component_hausdorff_one_image Γ F x _
        (isClosed_frontier.measurableSet.inter hOpen.measurableSet)
        (inter_subset_right.trans hE.subset)).symm
    _ ≤ _ := measure_mono hFron

end WP.V5.Local.ConformalWitness.AnchoredHull
