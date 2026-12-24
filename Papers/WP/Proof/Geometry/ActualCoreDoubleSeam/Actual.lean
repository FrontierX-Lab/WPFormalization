import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Factories
import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Actual

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.CoreDoubleSeam
open Set WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry PrimitiveAxisBridge WP.Critical.ShortConfiguration

section Core
variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (l : SL2Lift Γ) (hfg : Γ.FG) (hnc : ¬IsCyclic Γ)
local instance : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l
local notation "hK" => StrongFGCore.Classical.finitelyGenerated_core_geometry Γ l hfg hnc

/-- A full actual bordered model, native double and complete physical
boundary catalogue on the SAME finitely-generated Nielsen core. -/
def coreBorderedGeometry : BorderedGeometry.{0, 0} :=
  borderedGeometry l.group (CoreCover.coreDomain Γ) (FGCore.core_invariant Γ l)
    (CoreCover.coreDomain_closed Γ) (CoreCover.coreDomain_convex Γ) hK.2.1
    hK.1.choose hK.1.choose_spec (CompactCoreBoundary.core_boundary_compact Γ l hfg hnc) hK.2.2.1

def coreDoublingClassics : DoublingClassics (coreBorderedGeometry Γ l hfg hnc) :=
  doublingClassics l.group (CoreCover.coreDomain Γ) (FGCore.core_invariant Γ l)
    (CoreCover.coreDomain_closed Γ) (CoreCover.coreDomain_convex Γ) hK.2.1
    hK.1.choose hK.1.choose_spec (CompactCoreBoundary.core_boundary_compact Γ l hfg hnc) hK.2.2.1

def coreBoundaryRealization : BoundaryRealization (coreBorderedGeometry Γ l hfg hnc) :=
  boundaryRealization l.group (CoreCover.coreDomain Γ) (FGCore.core_invariant Γ l)
    (CoreCover.coreDomain_closed Γ) (CoreCover.coreDomain_convex Γ) hK.2.1
    hK.1.choose hK.1.choose_spec (CompactCoreBoundary.core_boundary_compact Γ l hfg hnc) hK.2.2.1

/-- FULL existing core surface record identity, not merely numerical area
or a metric-only model equivalence. -/
theorem coreBorderedGeometry_surface :
    (coreBorderedGeometry Γ l hfg hnc).surface = FGCore.coreSurface Γ l hfg hnc := by
  exact borderedGeometry_surface l.group (CoreCover.coreDomain Γ) (FGCore.core_invariant Γ l)
    (CoreCover.coreDomain_closed Γ) (CoreCover.coreDomain_convex Γ) hK.2.1
    hK.1.choose hK.1.choose_spec (CompactCoreBoundary.core_boundary_compact Γ l hfg hnc) hK.2.2.1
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

/-- Native full B of the original nonannular carrier's TRUE monodromy core. -/
def actualCoreBorderedGeometry : BorderedGeometry.{0, 0} :=
  coreBorderedGeometry (CarrierHull.carrierPSLGroup B hc l s z hz)
    (CarrierNative.inheritedLift B hc l s z hz)
    (CarrierHull.carrierPSLGroup_finitelyGenerated B hc l s z hz N hN)
    (CarrierHull.carrierPSLGroup_not_isCyclic B hc l s z hz N hN hNon)

def actualCoreDoublingClassics : DoublingClassics (actualCoreBorderedGeometry B hc l s z hz N hN hNon) :=
  coreDoublingClassics (CarrierHull.carrierPSLGroup B hc l s z hz)
    (CarrierNative.inheritedLift B hc l s z hz)
    (CarrierHull.carrierPSLGroup_finitelyGenerated B hc l s z hz N hN)
    (CarrierHull.carrierPSLGroup_not_isCyclic B hc l s z hz N hN hNon)

def actualCoreBoundaryRealization : BoundaryRealization (actualCoreBorderedGeometry B hc l s z hz N hN hNon) :=
  coreBoundaryRealization (CarrierHull.carrierPSLGroup B hc l s z hz)
    (CarrierNative.inheritedLift B hc l s z hz)
    (CarrierHull.carrierPSLGroup_finitelyGenerated B hc l s z hz N hN)
    (CarrierHull.carrierPSLGroup_not_isCyclic B hc l s z hz N hN hNon)

theorem actualCoreBorderedGeometry_surface :
    (actualCoreBorderedGeometry B hc l s z hz N hN hNon).surface =
      FGCore.actualCoreSurface B hc l s z hz N hN hNon :=
  coreBorderedGeometry_surface (CarrierHull.carrierPSLGroup B hc l s z hz)
    (CarrierNative.inheritedLift B hc l s z hz)
    (CarrierHull.carrierPSLGroup_finitelyGenerated B hc l s z hz N hN)
    (CarrierHull.carrierPSLGroup_not_isCyclic B hc l s z hz N hN hNon)
end Actual
end WP.V5.Stage1.CoreDoubleSeam
