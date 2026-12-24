import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Factories
import Papers.WP.Proof.Geometry.ActualFiniteCutBoundaryCircleSum
import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ComponentRegion

/-! The original closed model of a finite-area cut component, even when
the full ambient quotient has infinite-area funnels. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut

open ConvexDomain PrimitiveAxisBridge
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicCusps
open WP.V5.Stage1

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
include hz

/-- The actual lifted region covers exactly the downstairs complement
component through the same point. -/
theorem ambientComponentImage_eq_connectedComponentIn :
    ambientComponentImage Δ F z =
      connectedComponentIn (cutTrace Δ F)ᶜ (OrbitSurface.projection Δ z) := by
  let π := OrbitSurface.projection Δ
  let U := (cutTrace Δ F)ᶜ
  let V := connectedComponentIn U (π z)
  have hzU : π z ∈ U := hz
  have hzV : π z ∈ V := mem_connectedComponentIn hzU
  have hU : IsOpen U := (cutTrace_compact Δ F).isClosed.isOpen_compl
  let : LocallyPathConnectedSpace (OrbitSurface Δ) :=
    (OrbitSurface.isOpenQuotientMap_projection Δ).isQuotientMap.locallyPathConnectedSpace
  let : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp
    ((hU.connectedComponentIn).isConnected_iff_isPathConnected.mp
      ⟨⟨_,hzV⟩,isPreconnected_connectedComponentIn⟩)
  change π '' cutComponent Δ F z = V
  apply Subset.antisymm
  · have hPc : IsPreconnected (π '' cutComponent Δ F z) :=
      isPreconnected_connectedComponentIn.image _ (OrbitSurface.continuous_projection Δ).continuousOn
    apply hPc.subset_connectedComponentIn (mem_image_of_mem π (mem_cutComponent Δ F z hz))
    rintro _ ⟨p,hp,rfl⟩
    exact cutComponent_subset Δ F z hp
  · rw [← CyclicMetric.component_image_eq_region Δ V z hzV]
    apply image_mono
    exact connectedComponentIn_mono z (preimage_mono (connectedComponentIn_subset _ _))

/-- The closure upstairs is measured by the area of the original open
component. Only the actual null geodesic frontier is added. -/
theorem pieceDomain_area_eq_ambientComponentImage :
    OrbitSurface.area Γ (imageDomain Γ C) = OrbitSurface.area Δ (ambientComponentImage Δ F z) := by
  rw [pieceDomain_area_eq_interior Δ F z hz, ← ambientMap_image_component Δ F z]
  exact (ambientMap_area_image Δ F z _
    (componentOrbitImage_open Δ F z).measurableSet subset_rfl).symm

/-- The actual finite-area component has the existing geometric
Gauss–Bonnet model, with its physical cusp and geodesic boundary counts. -/
theorem exists_finite_area_component_borderedGeometry
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (hf : OrbitSurface.area Δ (ambientComponentImage Δ F z) ≠ ⊤) :
    ∃ B : BorderedGeometry.{0,0},
      B.surface.domain = C ∧
      B.surface.area univ = OrbitSurface.area Δ (ambientComponentImage Δ F z) ∧
      B.cusps = Nat.card (ParabolicCuspClass Γ) ∧
      B.boundaries = Nat.card (ConnectedComponents (boundary Γ C)) := by
  let hi := pieceDomain_invariant Δ F z
  let hc := pieceDomain_closed Δ F z
  let hconv := pieceDomain_geodesicallyConvex Δ F z
  let hg := pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
  have hI : z ∈ interior C := component_subset_interior_domain Δ F z (mem_cutComponent Δ F z hz)
  let hB := finiteCutBoundary_compact Δ F hs hd z hz
  have hArea : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤ := by
    rwa [pieceDomain_area_eq_ambientComponentImage Δ F z hz]
  let B := CoreDoubleSeam.borderedGeometry Γ C hi hc hconv hg z hI hB hArea
  have hQ : B.surface = quotientSurface Γ C hi hc hconv ⟨z,hI⟩ hg hArea :=
    CoreDoubleSeam.borderedGeometry_surface Γ C hi hc hconv hg z hI hB hArea
  refine ⟨B, by rw [hQ]; rfl, ?_, ?_, ?_⟩
  · rw [hQ]
    change canonicalArea Γ C univ = _
    rw [canonicalArea_univ Γ C hi hc, pieceDomain_area_eq_ambientComponentImage Δ F z hz]
  · exact CoreDoubleSeam.borderedGeometry_cusps Γ C hi hc hconv hg z hI hB hArea
  · exact CoreDoubleSeam.borderedGeometry_boundaries Γ C hi hc hconv hg z hI hB hArea

end WP.Geometry.HyperbolicModel.FiniteCut
