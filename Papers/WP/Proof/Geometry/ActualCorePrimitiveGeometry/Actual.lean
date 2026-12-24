import Papers.WP.Proof.Geometry.ActualCorePrimitiveGeometry.Geometry
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.Actual

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CoreCatalogue
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Critical.ShortConfiguration

section GenericCore
variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (l : SL2Lift Γ) (hfg : Γ.FG) (hnc : ¬IsCyclic Γ)
local instance : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l

/-- The genuine full native primitive geometry on the already constructed
ordinary finitely-generated core, not a replacement recursive catalogue. -/
def corePrimitiveGeometry : PrimitiveGeometry (FGCore.coreSurface Γ l hfg hnc) :=
  primitiveGeometry l.group (CoreCover.coreDomain Γ) (FGCore.core_invariant Γ l)
    (CoreCover.coreDomain_closed Γ) (CoreCover.coreDomain_convex Γ)
    (FGCore.Classical.finitelyGenerated_core_geometry Γ l hfg hnc).1
    (FGCore.Classical.finitelyGenerated_core_geometry Γ l hfg hnc).2.1
    (FGCore.Classical.finitelyGenerated_core_geometry Γ l hfg hnc).2.2

@[simp] theorem corePrimitiveGeometry_primitive :
    (corePrimitiveGeometry Γ l hfg hnc).Primitive = Classes.Primitive l.group := rfl

@[simp] theorem corePrimitiveGeometry_length (c : Classes.Primitive l.group) :
    (corePrimitiveGeometry Γ l hfg hnc).length c = Classes.length l.group c := rfl

theorem corePrimitiveGeometry_trace (c : Classes.Primitive l.group) :
    Subtype.val '' (corePrimitiveGeometry Γ l hfg hnc).trace c = Classes.trace l.group c :=
  primitiveGeometry_trace _ _ _ _ _ _ _ _ c

theorem corePrimitiveGeometry_mem_short (L : ℝ) (c : Classes.Primitive l.group) :
    c ∈ (corePrimitiveGeometry Γ l hfg hnc).short L ↔ Classes.length l.group c ≤ L :=
  primitiveGeometry_mem_short _ _ _ _ _ _ _ _ L c
end GenericCore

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

/-- Full actual primitive geometry on the SAME true-monodromy core surface
of the original nonannular finite network. -/
def actualCorePrimitiveGeometry : PrimitiveGeometry (FGCore.actualCoreSurface B hc l s z hz N hN hNon) :=
  corePrimitiveGeometry (CarrierHull.carrierPSLGroup B hc l s z hz)
    (CarrierNative.inheritedLift B hc l s z hz)
    (CarrierHull.carrierPSLGroup_finitelyGenerated B hc l s z hz N hN)
    (CarrierHull.carrierPSLGroup_not_isCyclic B hc l s z hz N hN hNon)

@[simp] theorem actualCorePrimitiveGeometry_primitive :
    (actualCorePrimitiveGeometry B hc l s z hz N hN hNon).Primitive =
      Classes.Primitive (CarrierNative.inheritedLift B hc l s z hz).group := rfl

@[simp] theorem actualCorePrimitiveGeometry_length
    (c : Classes.Primitive (CarrierNative.inheritedLift B hc l s z hz).group) :
    (actualCorePrimitiveGeometry B hc l s z hz N hN hNon).length c =
      Classes.length (CarrierNative.inheritedLift B hc l s z hz).group c := rfl
end Actual

end WP.V5.Stage1.CoreCatalogue
