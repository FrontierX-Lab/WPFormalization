import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.Geometry

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FGCore
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel
open WP.Critical.ShortConfiguration

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)

theorem actualPSL_discrete : DiscreteTopology (CarrierHull.carrierPSLGroup B hc l s z hz) :=
  DiscreteTopology.of_subset (CollarLifted.actual_sourceDeck_discrete B.surface)
    (CarrierHull.carrierPSLGroup_le_sourceDeck B hc l s z hz)

theorem actualPSL_free : IsCancelSMul (CarrierHull.carrierPSLGroup B hc l s z hz) ℍ := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  intro a x ha
  have he := sourceDeck_free B.surface
    ⟨(a : PSL2), CarrierHull.carrierPSLGroup_le_sourceDeck B hc l s z hz a.property⟩ x ha
  exact Subtype.ext (congrArg (fun a : sourceDeck B.surface => (a : PSL2)) he)

local instance : DiscreteTopology (CarrierHull.carrierPSLGroup B hc l s z hz) :=
  actualPSL_discrete B hc l s z hz
local instance : IsCancelSMul (CarrierHull.carrierPSLGroup B hc l s z hz) ℍ :=
  actualPSL_free B hc l s z hz

variable (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬WP.External.ShortFillingGeometry.SimpleTrace B γ)

/-- Actual finite-area quotient core of the TRUE graph image, built by the
existing literal domain/metric/area constructor and the isolated ordinary
finite-type core input. No paper-specific supporting piece is a premise. -/
def actualCoreSurface : QuotientSurface :=
  coreSurface (CarrierHull.carrierPSLGroup B hc l s z hz)
    (CarrierNative.inheritedLift B hc l s z hz)
    (CarrierHull.carrierPSLGroup_finitelyGenerated B hc l s z hz N hN)
    (CarrierHull.carrierPSLGroup_not_isCyclic B hc l s z hz N hN hNon)

theorem actualCoreSurface_domain : (actualCoreSurface B hc l s z hz N hN hNon).domain =
    closedGeodesicHull (CarrierHull.liftedPathCarrier B s z) :=
  (CarrierHull.liftedPathHull_eq_core B hc l s z hz).symm

theorem actualCoreSurface_group : (actualCoreSurface B hc l s z hz N hN hNon).Γ =
    PrimitiveAxisBridge.DeckGroup (CarrierNative.inheritedLift B hc l s z hz).group := rfl

/-- The actual core point map to the original source is defined on the
literal domain quotient; its injectivity is deliberately not assumed. -/
def actualCoreToSource : C((actualCoreSurface B hc l s z hz N hN hNon).Point, B.surface.Point) :=
  (CarrierNative.ambientMap B hc l s z hz).comp ⟨Subtype.val, continuous_subtype_val⟩

theorem actualCoreToSource_projection (x : ℍ)
    (hx : x ∈ (actualCoreSurface B hc l s z hz N hN hNon).domain) :
    actualCoreToSource B hc l s z hz N hN hNon
      ((actualCoreSurface B hc l s z hz N hN hNon).project x) = B.surface.project x := by
  have hp := coreSurface_projection (CarrierHull.carrierPSLGroup B hc l s z hz)
    (CarrierNative.inheritedLift B hc l s z hz)
    (CarrierHull.carrierPSLGroup_finitelyGenerated B hc l s z hz N hN)
    (CarrierHull.carrierPSLGroup_not_isCyclic B hc l s z hz N hN hNon) x hx
  exact (congrArg (CarrierNative.ambientMap B hc l s z hz) hp).trans
    (CarrierNative.ambientMap_projection B hc l s z hz x)

end WP.V5.Stage1.FGCore
