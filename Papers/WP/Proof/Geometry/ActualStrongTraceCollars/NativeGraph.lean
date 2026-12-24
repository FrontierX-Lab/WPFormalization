import Papers.WP.Proof.Geometry.ActualStrongTraceCollars.ActualStrong

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.StrongTrace
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.V5.Stage1.SupportRelativeCandidate WP.External.ShortComplementaryRegionGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ δ ∈ s, ¬SimpleTrace B δ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "C" => FiniteCut.pieceDomain l.group F z
local instance graphLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance graphLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
/-- The literal image of the SAME actual graph-monodromy carrier map. -/
def nativeGraph : Set (Q).model.surface.Point :=
  Set.range (CorePI1.actualCarrierPoint B hc l s z hz N hN hNon)

variable (D : NeighborhoodData N)
local notation "R" => RNRegion.nativeRegion B hc l s z hz N hN hNon D
local notation "J" => nativeGraph B hc l s z hz N hN hNon

/-- Exact graph membership under the SAME RN-to-core homeomorphism. The
proof uses its actual ambient triangle, with no global core-cover embedding
and no trace-surjectivity assumption for a different ambient surface. -/
theorem nativeRegionHomeomorph_graph_iff
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (p : D.region) :
    p.val ∈ N.support ↔
      (RNRegion.nativeRegionHomeomorph B hc l s z hz N hN hNon D hD p).val ∈ J := by
  constructor
  · intro hp
    exact ⟨⟨p.val,hp⟩,rfl⟩
  · rintro ⟨q,hq⟩
    have h := congrArg (Q).point hq
    rw [CorePI1.actualCarrierPoint_ambient] at h
    change q.val = (Q).point (NeighborhoodCore.neighborhoodPoint B hc l s z hz N hN hNon D hD p) at h
    rw [NeighborhoodCore.neighborhoodPoint_ambient] at h
    exact h ▸ q.property

/-- Genuine compactness of the SAME full finite graph in its own core. -/
theorem nativeGraph_compact : IsCompact J := by
  let : CompactSpace N.support := isCompact_iff_compactSpace.mp N.support_compact
  exact isCompact_range (CorePI1.actualCarrierPoint B hc l s z hz N hN hNon).continuous

/-- The SAME graph is contained in this very RN, not a separately chosen
neighborhood. This uses the actual continuous-map factorization. -/
theorem nativeGraph_subset_region
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) : J ⊆ (R hD) := by
  rintro _ ⟨p,rfl⟩
  exact ⟨NeighborhoodCore.graphInclusion B N D p,rfl⟩

/-- Full residual-region homeomorphism, retaining the actual SAME-D map. -/
def nativeResidualHomeomorph
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    {p : D.region | p.val ∉ N.support} ≃ₜ {p : (R hD) | p.val ∉ J} :=
  (RNRegion.nativeRegionHomeomorph B hc l s z hz N hN hNon D hD).subtype
    (fun p => not_congr (nativeRegionHomeomorph_graph_iff B hc l s z hz N hN hNon D hD p))

/-- Exact zero boundary is preserved when the genuine original collar is
carried into its SAME actual support core. -/
theorem native_spine_collars
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) :
    ∃ E : (BoundaryWalkSpace N D.rotation × Ici (0 : ℝ)) ≃ₜ
        {p : (R hD) | p.val ∉ J},
      ∀ q, (E (q,⟨0,by simp⟩)).val =
        (RNRegion.nativeBoundaryHomeomorph B hc l s z hz N hN hNon D hD q).val := by
  obtain ⟨E,hE⟩ := hC
  refine ⟨E.trans (nativeResidualHomeomorph B hc l s z hz N hN hNon D hD),?_⟩
  intro q
  change RNRegion.nativeRegionHomeomorph B hc l s z hz N hN hNon D hD (E (q,⟨0,by simp⟩)).val =
    RNRegion.nativeRegionHomeomorph B hc l s z hz N hN hNon D hD (D.boundaryHomeo q).val
  exact congrArg (RNRegion.nativeRegionHomeomorph B hc l s z hz N hN hNon D hD) (hE q)

end WP.V5.Stage1.StrongTrace
