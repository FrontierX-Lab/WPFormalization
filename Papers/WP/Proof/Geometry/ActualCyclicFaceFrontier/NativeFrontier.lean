import Papers.WP.Proof.Geometry.ActualCyclicFaceFrontier.NativeTopology
import Papers.WP.Proof.Geometry.ActualPhysicalBoundary.NativeSpace

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical Pointwise
namespace WP.V5.Stage1.CyclicFrontier
open Set _root_.Topology MeasureTheory
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open StrongTrace NativeFaces NativeFaceMetric CyclicMetric

/-- A closed ambient embedding preserves an open region's frontier up
to the genuine frontier of the whole ambient subspace. The latter term
must NOT be dropped for a partial core with physical boundary. -/
theorem closedEmbedding_frontier_open_image_subset
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : IsClosedEmbedding f) (A : Set X) (hA : IsOpen A) :
    frontier (f '' A) ⊆ f '' frontier A ∪ frontier (range f) := by
  obtain ⟨O,hO,himage⟩ := hf.isEmbedding.isInducing.image_eq_isOpen_inter_range hA
  intro p hp
  have hpcl : p ∈ f '' closure A := hf.closure_image_eq A ▸ hp.1
  obtain ⟨q,hq,rfl⟩ := hpcl
  by_cases hqA : q ∈ A
  · right
    refine ⟨subset_closure (mem_range_self q),?_⟩
    intro hqi
    apply hp.2
    rw [himage,interior_inter,hO.interior_eq]
    exact ⟨(himage ▸ (mem_image_of_mem f hqA)).1,hqi⟩
  · left
    exact ⟨q,⟨hq,fun h => hqA (interior_subset h)⟩,rfl⟩

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "D" => FiniteCut.pieceDomain l.group F z
local notation "J" => CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- The literal full-orbit image of the original native core is EXACTLY
its genuine closed convex orbit-domain; no full-domain substitution. -/
theorem actual_native_full_orbit_range : range J = imageDomain K D := by
  apply Subset.antisymm
  · rintro p ⟨q,rfl⟩
    exact actual_full_orbit_mem_domain B hc l s z hz N hN hNon q
  · intro p hp
    obtain ⟨q,hq⟩ := (RNRegion.actualCoreSpaceHomeomorph B hc l s z hz N hN hNon).surjective ⟨p,hp⟩
    exact ⟨q,congrArg Subtype.val hq⟩

/-- For EVERY actual face, the full-orbit frontier maps either to the
original graph or to the REAL physical core boundary. This includes
boundary cylinders and does not silently use the plane-only statement. -/
theorem actual_native_full_face_frontier_subset
    (c : graphFaces B hc l s z hz N hN hNon) :
    frontier (J '' graphFaceRegion B hc l s z hz N hN hNon c) ⊆
      J '' nativeGraph B hc l s z hz N hN hNon ∪ frontier (imageDomain K D) := by
  have h := closedEmbedding_frontier_open_image_subset J
    (actual_native_full_orbit_closedEmbedding B hc l s z hz N hN hNon) _
      (actual_native_face_region_open B hc l s z hz N hN hNon c)
  rw [actual_native_full_orbit_range B hc l s z hz N hN hNon] at h
  exact h.trans (union_subset_union
    (image_mono (actual_native_face_frontier_subset_graph B hc l s z hz N hN hNon c)) subset_rfl)

/-- The concrete actual cyclic-cover representative's frontier has the
same true graph/physical-boundary alternative. Local graph-side counting
may use the first term; physical cuff flux belongs to the second term. -/
theorem actual_component_frontier_graph_or_physical_boundary
    (c : graphFaces B hc l s z hz N hN hNon) (x : ℍ) :
    let U := J '' graphFaceRegion B hc l s z hz N hN hNon c
    let H := componentGroup K U x
    let A := OrbitSurface.projection H '' connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x
    letI : DiscreteTopology H := SubgroupLoops.discrete_of_le H K (componentGroup_le K U x)
    letI : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H K (componentGroup_le K U x)
    frontier A ⊆ SubgroupLoops.inclusion H K (componentGroup_le K U x) ⁻¹'
      (J '' nativeGraph B hc l s z hz N hN hNon ∪ frontier (imageDomain K D)) := by
  exact (component_quotient_frontier_maps_frontier K _ x).trans
    (preimage_mono (actual_native_full_face_frontier_subset B hc l s z hz N hN hNon c))

end WP.V5.Stage1.CyclicFrontier
