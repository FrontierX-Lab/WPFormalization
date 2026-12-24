import Papers.WP.Proof.Topology.ActualFiniteCutOriginalIntrinsicPiece
import Papers.WP.Proof.External.ShortIntrinsicCompletionGeometry
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology MeasureTheory

namespace WP.Geometry.HyperbolicModel.FiniteCut.RegionCompletion

open PrimitiveAxisBridge ConvexDomain OriginalBD IntrinsicBoundary
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicCompletionGeometry

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "U" => cutComponent Δ F z
local notation "Ω" => ambientComponentImage Δ F z

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
theorem closedPieceAmbientMap_range : range (closedPieceAmbientMap Δ F z) =
    OrbitSurface.projection Δ '' C := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨x, hx, he⟩ := q.property
    refine ⟨x, hx, ?_⟩
    change OrbitSurface.projection Δ x = ambientMap Δ F z q.val
    rw [← he, ambientMap_project]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨restrictedProjection Γ C ⟨x, hx⟩, rfl⟩

include hz hs hd in
/-- Properness is of the actual closed-piece map, not compactness of its whole carrier. -/
theorem ambient_proper : IsProperMap (closedPieceAmbientMap Δ F z) :=
  isProperMap_iff_isCompact_preimage.mpr
    ⟨closedPieceAmbientMap_continuous Δ F z,
      fun _ hK => closedPieceAmbientMap_compact_preimage Δ F z hz hs hd _ hK⟩

include hz hs hd in
theorem ambient_closed_domain_image : IsClosed (OrbitSurface.projection Δ '' C) := by
  rw [← closedPieceAmbientMap_range]
  exact (ambient_proper Δ F z hz hs hd).isClosed_range

include hz hs hd in
theorem closure_ambientComponentImage : closure Ω = OrbitSurface.projection Δ '' C := by
  apply Subset.antisymm
  · apply closure_minimal
    · exact image_mono subset_closure
    · exact ambient_closed_domain_image Δ F z hz hs hd
  · exact image_closure_subset_closure_image (OrbitSurface.continuous_projection Δ)

include hz hs hd in
/-- Physical boundary images give exactly the ambient frontier, including duplicate cut sides. -/
theorem frontier_ambientComponentImage : frontier Ω = OrbitSurface.projection Δ '' frontier C := by
  rw [frontier, (ambientComponentImage_open Δ F z).interior_eq,
    closure_ambientComponentImage Δ F z hz hs hd]
  ext p
  constructor
  · rintro ⟨⟨x, hx, he⟩, hp⟩
    refine ⟨x, (mem_frontier_iff_notMem_interior hx).mpr ?_, he⟩
    intro hi
    apply hp
    exact ⟨x, (pieceDomain_interior_eq_component Δ F z hz) ▸ hi, he⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, (pieceDomain_closed Δ F z).frontier_subset hx, rfl⟩, ?_⟩
    rintro ⟨y, hy, he⟩
    apply cutComponent_subset Δ F z hy
    change OrbitSurface.projection Δ y ∈ cutTrace Δ F
    rw [he]
    exact pieceDomain_frontier_subset_cut Δ F z hz hx

include hz in
/-- Canonical intrinsic area equals the actual ambient interior area; no double normalization. -/
theorem canonical_area_interior : OrbitSurface.area Δ Ω = canonicalArea Γ C univ := by
  calc
    _ = OrbitSurface.area Γ (componentOrbitImage Δ F z) := by
      rw [← ambientMap_image_component]
      exact ambientMap_area_image Δ F z _ (componentOrbitImage_open Δ F z).measurableSet subset_rfl
    _ = OrbitSurface.area Γ (imageDomain Γ C) := (pieceDomain_area_eq_interior Δ F z hz).symm
    _ = _ := (canonicalArea_univ Γ C (pieceDomain_invariant Δ F z)
      (pieceDomain_closed Δ F z)).symm

variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
local notation "B" => borderedGeometry Δ F z hz hf hs hd
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz
local notation "SΔ" => CompleteFiniteType.completeBorderedGeometry Δ hf
local notation "P" => intrinsicPiece Δ F z hz hf hs hd
local notation "R" => boundaryRealization Δ F z hz hf hs hd
local notation "Φ" => ambientPrimitiveImage Δ F z hz hs hd

theorem ambient_boundary_image :
    closedPieceAmbientMap Δ F z '' intrinsicBoundary B =
      OrbitSurface.projection Δ '' frontier C := by
  change closedPieceAmbientMap Δ F z '' ((Q).project '' frontier C) = _
  rw [image_image]
  apply Set.EqOn.image_eq
  intro x hx
  exact finiteCutQuotientSurface_ambient_project Δ hf F hs hd z hz x
    ((pieceDomain_closed Δ F z).frontier_subset hx)

theorem canonical_frontier :
    frontier ((P).point '' intrinsicInterior (P).model) =
      ⋃ j, (SΔ).curves.trace ((P).primitiveProjection ((P).boundary.curve j)) := by
  change frontier (closedPieceAmbientMap Δ F z '' intrinsicInterior B) =
    ⋃ j, (SΔ).curves.trace (Φ ((R).curve j))
  rw [ambient_image_interior, frontier_ambientComponentImage Δ F z hz hs hd,
    ← ambient_boundary_image Δ F z hz hs hd hf]
  rw [← (R).cover, image_iUnion]
  exact iUnion_congr fun j => ambientPrimitiveImage_trace Δ F z hz hs hd hf ((R).curve j)

theorem canonical_area : (SΔ).surface.area ((P).point '' intrinsicInterior (P).model) =
    (P).model.surface.area univ := by
  change OrbitSurface.area Δ (closedPieceAmbientMap Δ F z '' intrinsicInterior B) =
    canonicalArea Γ C univ
  rw [ambient_image_interior]
  exact canonical_area_interior Δ F z hz

/-- Both original semantic fields are proved on the same actual canonical data. -/
theorem intrinsicRegionData : IntrinsicRegionData SΔ P where
  frontier_image := canonical_frontier Δ F z hz hs hd hf
  area_image := canonical_area Δ F z hz hs hd hf

theorem actualPoint_complete : CompleteSpace (Q).Point := by
  change CompleteSpace (Space Γ C)
  let : ProperSpace (Space Γ C) := ProperSpace.of_isClosed
    (imageDomain_closed Γ C (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z))
  infer_instance

end WP.Geometry.HyperbolicModel.FiniteCut.RegionCompletion
