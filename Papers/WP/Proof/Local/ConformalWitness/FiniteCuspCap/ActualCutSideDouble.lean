import Papers.WP.Proof.Geometry.ActualCorePrimitiveGeometry.DoubleArea
import Papers.WP.Proof.Geometry.ActualFiniteCutCanonicalArea
import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ComponentRegion
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspSeparation

/-! Metric double of an actual finite waist side on a possibly infinite-area
surface. All area is inherited through the genuine open side and its
geodesic boundary has zero area. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.FiniteCuspCap

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Stage1.CyclicMetric WP.V5.Stage1.CoreCatalogue

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The upstairs cut component projects onto the whole connected component
of the actual finite-cut complement. -/
theorem actual_cut_component_image_eq (F : Finset (Classes.Primitive Γ))
    (z : ℍ) (hz : z ∈ cutOpen Γ F) :
    ambientComponentImage Γ F z =
      connectedComponentIn (cutTrace Γ F)ᶜ (OrbitSurface.projection Γ z) := by
  let π := OrbitSurface.projection Γ
  let T := (cutTrace Γ F)ᶜ
  let V := connectedComponentIn T (π z)
  let U := cutComponent Γ F z
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  have hzU : z ∈ U := mem_connectedComponentIn hz
  have hUV : π '' U ⊆ V := by
    have hPre : IsPreconnected (π '' U) := isPreconnected_connectedComponentIn.image _
      (OrbitSurface.continuous_projection Γ).continuousOn
    exact hPre.subset_connectedComponentIn (mem_image_of_mem π hzU)
      (image_subset_iff.mpr (connectedComponentIn_subset (π ⁻¹' T) z))
  have hEq : U = connectedComponentIn (π ⁻¹' V) z := by
    apply Subset.antisymm
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hzU
        (image_subset_iff.mp hUV)
    · exact connectedComponentIn_mono z (preimage_mono (connectedComponentIn_subset T (π z)))
  have hOpen : IsOpen V := (cutTrace_compact Γ F).isClosed.isOpen_compl.connectedComponentIn
  let : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp
    (hOpen.isConnected_iff_isPathConnected.mp ⟨⟨π z, mem_connectedComponentIn hz⟩,
      isPreconnected_connectedComponentIn⟩)
  change π '' U = V
  rw [hEq]
  exact component_image_eq_region Γ V z (mem_connectedComponentIn hz)

/-- The actual side area and its intrinsic closed orbit-core area agree. This
uses no finite-area condition on the whole ambient surface. -/
theorem actual_cut_closed_component_area_eq (F : Finset (Classes.Primitive Γ))
    (z : ℍ) (hz : z ∈ cutOpen Γ F) :
    OrbitSurface.area (pieceGroup Γ F z) (imageDomain (pieceGroup Γ F z) (pieceDomain Γ F z)) =
      OrbitSurface.area Γ (connectedComponentIn (cutTrace Γ F)ᶜ (OrbitSurface.projection Γ z)) := by
  rw [pieceDomain_area_eq_interior Γ F z hz,
    ← ambientMap_area_image Γ F z _ (componentOrbitImage_open Γ F z).measurableSet subset_rfl,
    ambientMap_image_component, actual_cut_component_image_eq Γ F z hz]

/-- The true geodesic double of an original finite side has finite
hyperbolic area, even if the original whole surface has infinite area. -/
theorem actual_finite_cut_side_double_finite_area
    (F : Finset (Classes.Primitive Γ)) (z : ℍ) (hz : z ∈ cutOpen Γ F)
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (hfinite : OrbitSurface.area Γ
      (connectedComponentIn (cutTrace Γ F)ᶜ (OrbitSurface.projection Γ z)) ≠ ⊤) :
    let K := pieceGroup Γ F z
    let C := pieceDomain Γ F z
    let ho := (pieceDomain_interior_eq_component Γ F z hz).symm ▸
      (mem_connectedComponentIn hz : z ∈ cutComponent Γ F z)
    let hGeo := pieceDomain_locallyGeodesicBoundary Γ F hs hd z hz
    let hi := pieceDomain_invariant Γ F z
    let hc := pieceDomain_closed Γ F z
    let hConv := pieceDomain_geodesicallyConvex Γ F z
    letI := wallEvenSL_discrete K C hi hc hConv hGeo z ho
    letI := wallEvenSL_free K C hi hc hConv hGeo z ho
    OrbitSurface.area (wallEvenSL K C z ho) univ ≠ ⊤ := by
  dsimp only
  refine even_finite_area _ _ (pieceDomain_invariant Γ F z) (pieceDomain_closed Γ F z)
    (pieceDomain_geodesicallyConvex Γ F z) (pieceDomain_locallyGeodesicBoundary Γ F hs hd z hz)
    z _ ?_
  rw [actual_cut_closed_component_area_eq Γ F z hz]
  exact hfinite

end WP.V5.Local.ConformalWitness.FiniteCuspCap
