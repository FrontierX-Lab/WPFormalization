import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Simplicity
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.Actual
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.StrongClassical

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CompactCoreBoundary
open Set WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry PrimitiveAxisBridge WP.Critical.ShortConfiguration

section Core
variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (l : SL2Lift Γ) (hfg : Γ.FG) (hnc : ¬IsCyclic Γ)
local instance : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l

include hfg hnc in
/-- The approved normal projected-frontier clause gives compactness of the
SAME actual physical boundary subtype, through a proved quotient identity. -/
theorem core_boundary_compact : IsCompact (ConvexDomain.boundary l.group (CoreCover.coreDomain Γ)) :=
  boundary_compact_of_projected_frontier l.group (CoreCover.coreDomain Γ)
    (FGCore.core_invariant Γ l) (CoreCover.coreDomain_closed Γ)
    (StrongFGCore.Classical.finitelyGenerated_core_geometry Γ l hfg hnc).2.2.2

/-- The entire true native boundary catalogue; no cutoff or substitute
curve type occurs. -/
def coreBoundaryClasses : Finset (Classes.Primitive l.group) :=
  boundaryClasses l.group (CoreCover.coreDomain Γ) (FGCore.core_invariant Γ l)
    (CoreCover.coreDomain_closed Γ)
    (StrongFGCore.Classical.finitelyGenerated_core_geometry Γ l hfg hnc).2.1
    (core_boundary_compact Γ l hfg hnc)

theorem mem_coreBoundaryClasses (c : Classes.Primitive l.group) :
    c ∈ coreBoundaryClasses Γ l hfg hnc ↔
      Classes.trace l.group c ⊆ frontier (ConvexDomain.imageDomain l.group (CoreCover.coreDomain Γ)) :=
  mem_boundaryClasses _ _ _ _ _ _ c
end Core

section Actual
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local instance : DiscreteTopology (CarrierHull.carrierPSLGroup B hc l s z hz) :=
  FGCore.actualPSL_discrete B hc l s z hz
local instance : IsCancelSMul (CarrierHull.carrierPSLGroup B hc l s z hz) ℍ :=
  FGCore.actualPSL_free B hc l s z hz

/-- Complete boundary catalogue of the SAME actual original nonannular
carrier core, derived from normal geometry and own finite-catalogue proofs. -/
def actualCoreBoundaryClasses : Finset (Classes.Primitive (CarrierNative.inheritedLift B hc l s z hz).group) :=
  coreBoundaryClasses (CarrierHull.carrierPSLGroup B hc l s z hz)
    (CarrierNative.inheritedLift B hc l s z hz)
    (CarrierHull.carrierPSLGroup_finitelyGenerated B hc l s z hz N hN)
    (CarrierHull.carrierPSLGroup_not_isCyclic B hc l s z hz N hN hNon)

theorem mem_actualCoreBoundaryClasses
    (c : Classes.Primitive (CarrierNative.inheritedLift B hc l s z hz).group) :
    c ∈ actualCoreBoundaryClasses B hc l s z hz N hN hNon ↔
      Classes.trace (CarrierNative.inheritedLift B hc l s z hz).group c ⊆
        frontier (ConvexDomain.imageDomain (CarrierNative.inheritedLift B hc l s z hz).group
          (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz))) :=
  mem_coreBoundaryClasses _ _ _ _ c
end Actual

end WP.V5.Stage1.CompactCoreBoundary
