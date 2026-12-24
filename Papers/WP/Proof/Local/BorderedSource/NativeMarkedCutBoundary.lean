import Papers.WP.Proof.Local.BorderedSource.SameCorePrimitiveEquivalence
import Papers.WP.Proof.Topology.ActualFiniteCutCanonicalRegion
import Papers.WP.Proof.Geometry.ActualCutNeighborhood.BoundaryEmbedding

/-! A valued native cap lands in the literal closed physical one-waist
piece and its chosen boundary point lands on the actual inherited cuff. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.CoreCover
open WP.Critical.PantsCluster

universe u v

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤)
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz
local notation "B₀" => OriginalBD.borderedGeometry Δ F z hz hf hs hd
local notation "Ω" => ambientComponentImage Δ F z

/-- With one actual inherited waist the exact point map is a closed
embedding, has the full original closed image, and sends the native
boundary to the original waist traces. -/
theorem nativeMarkedCut_one_boundary_geometry
    {Γ : SurfaceGroup} {Y : BorderedGeometry.{u,v}}
    (Ccut : CoreCoordinateRealization Q Γ) (Cnative : CoreCoordinateRealization Y.surface Γ)
    (hOne : (B₀).boundaries = 1) :
    let f := closedPieceAmbientMap Δ F z ∘ (Ccut.point ∘ Cnative.point.symm)
    IsClosedEmbedding f ∧ range f = closure Ω ∧ f '' intrinsicBoundary Y ⊆ cutTrace Δ F := by
  intro f
  have hTop (h : QuotientGeometrySpecification Γ) :
      (inferInstance : TopologicalSpace (WP.V5.Local.Representation.OrbitSurface Γ)) =
        (metricSpaceFromSpecification Γ h).toUniformSpace.toTopologicalSpace := by
    rcases h with ⟨_,_,_,_,_,_,_,_⟩
    rfl
  let _ : MetricSpace (WP.V5.Local.Representation.OrbitSurface Γ) :=
    (metricSpaceFromSpecification Γ Cnative.geometry).replaceTopology (hTop Cnative.geometry)
  let I₁ : CorePoint Γ ≃ᵢ Y.surface.Point := ⟨Cnative.point,Cnative.point_isometry⟩
  let I₂ : CorePoint Γ ≃ᵢ (Q).Point := ⟨Ccut.point,Ccut.point_isometry⟩
  let J := I₁.symm.trans I₂
  let P := IntrinsicBoundary.intrinsicPiece Δ F z hz hf hs hd
  have hP : IsProperMap (closedPieceAmbientMap Δ F z) :=
    RegionCompletion.ambient_proper Δ F z hz hs hd
  have hInj : Function.Injective (closedPieceAmbientMap Δ F z) :=
    WP.V5.Stage1.CutNeighborhood.intrinsic_point_injective_of_one_boundary P
      (RegionCompletion.intrinsicRegionData Δ F z hz hs hd hf) hOne
  have hEmb := IsClosedEmbedding.of_continuous_injective_isClosedMap hP.continuous hInj hP.isClosedMap
  have hRange : range f = range (closedPieceAmbientMap Δ F z) :=
    J.surjective.range_comp (closedPieceAmbientMap Δ F z)
  refine ⟨hEmb.comp J.toHomeomorph.isClosedEmbedding,?_,?_⟩
  · rw [hRange,RegionCompletion.closedPieceAmbientMap_range Δ F z,
      ← RegionCompletion.closure_ambientComponentImage Δ F z hz hs hd]
  · rintro _ ⟨p,hp,rfl⟩
    let q := J p
    have hI : q ∉ intrinsicInterior B₀ := by
      rw [← sameMarkedCore_image_intrinsicInterior (B:=Y) (D:=B₀) Cnative Ccut]
      rintro ⟨s,hs,he⟩
      have hEq : J s = J p := he
      exact Set.disjoint_left.mp (intrinsic_interior_disjoint_boundary Y) (J.injective hEq ▸ hs) hp
    have hB : q ∈ intrinsicBoundary B₀ := by
      have h : q ∈ intrinsicInterior B₀ ∪ intrinsicBoundary B₀ := by
        rw [intrinsic_interior_union_boundary]
        exact mem_univ q
      exact h.resolve_left hI
    have h : closedPieceAmbientMap Δ F z q ∈ closedPieceAmbientMap Δ F z '' intrinsicBoundary B₀ :=
      mem_image_of_mem _ hB
    rw [RegionCompletion.ambient_boundary_image Δ F z hz hs hd hf] at h
    obtain ⟨x,hx,he⟩ := h
    have hCut := pieceDomain_frontier_subset_cut Δ F z hz hx
    change closedPieceAmbientMap Δ F z q ∈ cutTrace Δ F
    rw [← he]
    exact hCut

end WP.V5.Local.BorderedSource
