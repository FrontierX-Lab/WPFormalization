import Papers.WP.Proof.Geometry.ActualRNRegion.CoreEmbedding

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.RNRegion
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ δ ∈ s, ¬SimpleTrace B δ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "CY" => WP.Topology.FiniteCyclicInterval.classics
variable (D : NeighborhoodData N)

/-- Every original RN cycle, including inessential/peripheral ones, is
represented in the literal compact native RN image. -/
theorem cycleInCore_trace_subset_nativeRegion
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (c : D.rotation.BoundaryCycle N) :
    (RNBoundary.cycleInCore B hc l s z hz N hN hNon D hD c).trace ⊆
      nativeRegion B hc l s z hz N hN hNon D hD := by
  rintro _ ⟨t, rfl⟩
  exact ⟨(D.boundaryHomeo ((cycleClosedLoop N D.rotation CY c).map t)).val, rfl⟩

/-- Actual frontier cycles remain simple IN the same core. The proof uses
the exact original point-map triangle; it does not assume that the full
ambient covering projection is globally injective. -/
theorem cycleInCore_simple
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (c : D.rotation.BoundaryCycle N) :
    (RNBoundary.cycleInCore B hc l s z hz N hN hNon D hD c).Simple := by
  intro a ha b hb he
  apply frontierCycle_simple B N D CY c ha hb
  have hh := congrArg (CoreLoopPrimitive.coreAmbientMap B hc l s z hz N hN hNon) he
  change (ClosedLoop.postcompose (RNBoundary.cycleInCore B hc l s z hz N hN hNon D hD c)
    (CoreLoopPrimitive.coreAmbientMap B hc l s z hz N hN hNon)).map a =
      (ClosedLoop.postcompose (RNBoundary.cycleInCore B hc l s z hz N hN hNon D hD c)
        (CoreLoopPrimitive.coreAmbientMap B hc l s z hz N hN hNon)).map b at hh
  rwa [RNBoundary.cycleInCore_ambient] at hh

/-- Distinct literal RN cycles are disjoint in the native core, with no
identification of their eventual ambient tightened geodesics. -/
theorem cycleInCore_disjoint
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (c d : D.rotation.BoundaryCycle N) (hne : c ≠ d) :
    Disjoint (RNBoundary.cycleInCore B hc l s z hz N hN hNon D hD c).trace
      (RNBoundary.cycleInCore B hc l s z hz N hN hNon D hD d).trace := by
  rw [Set.disjoint_left]
  rintro p ⟨a, ha⟩ ⟨b, hb⟩
  have hx : (CoreLoopPrimitive.coreAmbientMap B hc l s z hz N hN hNon) p ∈
      (frontierCycle B N D CY c).trace := by
    refine ⟨a, ?_⟩
    have hh := congrArg (CoreLoopPrimitive.coreAmbientMap B hc l s z hz N hN hNon) ha
    change (ClosedLoop.postcompose (RNBoundary.cycleInCore B hc l s z hz N hN hNon D hD c)
      (CoreLoopPrimitive.coreAmbientMap B hc l s z hz N hN hNon)).map a = _ at hh
    rwa [RNBoundary.cycleInCore_ambient] at hh
  have hy : (CoreLoopPrimitive.coreAmbientMap B hc l s z hz N hN hNon) p ∈
      (frontierCycle B N D CY d).trace := by
    refine ⟨b, ?_⟩
    have hh := congrArg (CoreLoopPrimitive.coreAmbientMap B hc l s z hz N hN hNon) hb
    change (ClosedLoop.postcompose (RNBoundary.cycleInCore B hc l s z hz N hN hNon D hD d)
      (CoreLoopPrimitive.coreAmbientMap B hc l s z hz N hN hNon)).map b = _ at hh
    rwa [RNBoundary.cycleInCore_ambient] at hh

  exact Set.disjoint_left.mp (frontierCycle_disjoint B N D CY hne) hx hy

end WP.V5.Stage1.RNRegion
