import Papers.WP.Proof.Geometry.ActualRNRegion.Paths
import Papers.WP.Proof.Critical.ActualRNBoundary.NativeCycles
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.RNRegion
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.Critical.ShortConfiguration WP.V5.Local WP.V5.Local.Joint

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ δ ∈ s, ¬SimpleTrace B δ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
variable (D : NeighborhoodData N)

/-- The actual RN map is a topological embedding into the SAME completed
core. Its composite with the true ambient point map is literally subtype
inclusion; no embedding of arbitrary covers is assumed. -/
theorem neighborhoodPoint_isEmbedding
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    Topology.IsEmbedding (NeighborhoodCore.neighborhoodPoint B hc l s z hz N hN hNon D hD) := by
  apply Topology.IsEmbedding.of_comp
    (NeighborhoodCore.neighborhoodPoint B hc l s z hz N hN hNon D hD).continuous
    (CoreLoopPrimitive.coreAmbientMap B hc l s z hz N hN hNon).continuous
  have he : (CoreLoopPrimitive.coreAmbientMap B hc l s z hz N hN hNon) ∘
      (NeighborhoodCore.neighborhoodPoint B hc l s z hz N hN hNon D hD) = Subtype.val := by
    funext p
    exact NeighborhoodCore.neighborhoodPoint_ambient B hc l s z hz N hN hNon D hD p
  rw [he]
  exact Topology.IsEmbedding.subtypeVal

/-- This is a COMPACT actual embedded region, with closed image in the
native core, not just an abstract pi1-surjective continuous map. -/
theorem neighborhoodPoint_isClosedEmbedding
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    Topology.IsClosedEmbedding (NeighborhoodCore.neighborhoodPoint B hc l s z hz N hN hNon D hD) := by
  let : CompactSpace D.region := isCompact_iff_compactSpace.mp D.compact
  exact (NeighborhoodCore.neighborhoodPoint B hc l s z hz N hN hNon D hD).continuous.isClosedEmbedding
    (neighborhoodPoint_isEmbedding B hc l s z hz N hN hNon D hD).injective

/-- The literal native image of the actual RN, with no new selected region. -/
def nativeRegion (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    Set (Q).model.surface.Point :=
  Set.range (NeighborhoodCore.neighborhoodPoint B hc l s z hz N hN hNon D hD)

theorem nativeRegion_compact
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    IsCompact (nativeRegion B hc l s z hz N hN hNon D hD) := by
  let : CompactSpace D.region := isCompact_iff_compactSpace.mp D.compact
  exact isCompact_range (NeighborhoodCore.neighborhoodPoint B hc l s z hz N hN hNon D hD).continuous

theorem nativeRegion_subset_interior
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    nativeRegion B hc l s z hz N hN hNon D hD ⊆ intrinsicInterior (Q).model := by
  rintro _ ⟨p, rfl⟩
  exact NeighborhoodCore.neighborhoodPoint_interior B hc l s z hz N hN hNon D hD p

/-- Exact original point-map image, including the RN's physical frontier. -/
theorem nativeRegion_ambient
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    (Q).point '' nativeRegion B hc l s z hz N hN hNon D hD = D.region := by
  ext p
  constructor
  · rintro ⟨q, ⟨a, rfl⟩, rfl⟩
    exact (NeighborhoodCore.neighborhoodPoint_ambient B hc l s z hz N hN hNon D hD a).symm ▸ a.property
  · intro hp
    refine ⟨_, ⟨⟨p, hp⟩, rfl⟩, ?_⟩
    exact NeighborhoodCore.neighborhoodPoint_ambient B hc l s z hz N hN hNon D hD ⟨p, hp⟩

/-- Native compact-region topology is transported through the actual map,
not through an arbitrary model or a new compatibility field. -/
def nativeRegionHomeomorph
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    D.region ≃ₜ nativeRegion B hc l s z hz N hN hNon D hD :=
  (neighborhoodPoint_isEmbedding B hc l s z hz N hN hNon D hD).toHomeomorph

/-- The graph's normal hypotheses give path connectedness of the native
RN image, without assuming its complement/end classification. -/
theorem nativeRegion_isPathConnected
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (p : N.support) :
    IsPathConnected (nativeRegion B hc l s z hz N hN hNon D hD) := by
  let := region_pathConnected N D p
  exact isPathConnected_range (NeighborhoodCore.neighborhoodPoint B hc l s z hz N hN hNon D hD).continuous

end WP.V5.Stage1.RNRegion
