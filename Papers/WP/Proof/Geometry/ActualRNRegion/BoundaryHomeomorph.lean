import Papers.WP.Proof.Geometry.ActualRNRegion.Frontier
import Papers.WP.Proof.Geometry.ActualRNRegion.Cycles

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

theorem nativeRegionHomeomorph_frontier_iff
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (p : D.region) :
    p.val ∈ frontier D.region ↔
      (nativeRegionHomeomorph B hc l s z hz N hN hNon D hD p).val ∈
        frontier (nativeRegion B hc l s z hz N hN hNon D hD) := by
  let q := NeighborhoodCore.neighborhoodPoint B hc l s z hz N hN hNon D hD p
  have hq := NeighborhoodCore.neighborhoodPoint_interior B hc l s z hz N hN hNon D hD p
  have he := NeighborhoodCore.neighborhoodPoint_ambient B hc l s z hz N hN hNon D hD p
  have hd := Set.ext_iff.mp (coreInterior_preimage_native_frontier B hc l s z hz N hN hNon D hD)
    (⟨q, hq⟩ : intrinsicInterior (Q).model)
  change (Q).point q ∈ frontier D.region ↔ q ∈
    frontier (nativeRegion B hc l s z hz N hN hNon D hD) at hd
  rwa [he] at hd

/-- The original literal dart boundary space is homeomorphic to the physical
frontier of the SAME compact native RN image. This is the frontier of the
actual image region, not the empty frontier of subtype `univ`. -/
def nativeBoundaryHomeomorph
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    BoundaryWalkSpace N D.rotation ≃ₜ
      {p : nativeRegion B hc l s z hz N hN hNon D hD //
        p.val ∈ frontier (nativeRegion B hc l s z hz N hN hNon D hD)} :=
  D.boundaryHomeo.trans ((nativeRegionHomeomorph B hc l s z hz N hN hNon D hD).subtype
    (nativeRegionHomeomorph_frontier_iff B hc l s z hz N hN hNon D hD))

/-- Full original boundary point-map compatibility. -/
theorem nativeBoundaryHomeomorph_ambient
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (p : BoundaryWalkSpace N D.rotation) :
    (Q).point (nativeBoundaryHomeomorph B hc l s z hz N hN hNon D hD p).val.val =
      (D.boundaryHomeo p).val.val :=
  NeighborhoodCore.neighborhoodPoint_ambient B hc l s z hz N hN hNon D hD (D.boundaryHomeo p).val

/-- The retained native cycles are EXACTLY the homeomorphism's original
cycle parametrizations, including traversal and labels. -/
theorem nativeBoundaryHomeomorph_cycle
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (c : D.rotation.BoundaryCycle N) (t : unitInterval) :
    (nativeBoundaryHomeomorph B hc l s z hz N hN hNon D hD
      ((cycleClosedLoop N D.rotation WP.Topology.FiniteCyclicInterval.classics c).map t)).val.val =
      (RNBoundary.cycleInCore B hc l s z hz N hN hNon D hD c).map t := rfl

end WP.V5.Stage1.RNRegion
