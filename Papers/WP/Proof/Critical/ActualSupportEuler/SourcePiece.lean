import Papers.WP.Proof.Critical.ActualSupportEuler.Native
import Papers.WP.Proof.Geometry.ActualCorePI1.Coordinates

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.SupportEuler
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFundamentalGroupGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Critical.ShortConfiguration

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance sourceLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance sourceLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- Construct the original interface on the SAME source-transported actual
finite-cut piece. Genus/Euler metadata and the point homeomorphism are the
already proved literal ULift data. -/
theorem sourceCut_surfaceClassics (F : Finset (Classes.Primitive l.group))
    (z : ℍ) (hz : z ∈ FiniteCut.cutOpen l.group F)
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d)) :
    SurfaceFundamentalGroupClassics (IntrinsicULift.sourcePiece B hc l
      (FiniteCut.IntrinsicBoundary.intrinsicPiece l.group F z hz
        (CoherentLift.source_lift_finite_area B.surface hc l) hs hd)).model :=
  liftSurfaceClassics _ (native_surfaceClassics l.group F z hz
    (CoherentLift.source_lift_finite_area B.surface hc l) hs hd)

/-- The SAME original supporting core produced from the true monodromy
has its actual surface-generator lower bound. No SF assumption remains. -/
theorem actualCorePiece_surfaceClassics (s : Finset B.curves.Primitive)
    (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
    (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
    (hN : N.support = carrier B s)
    (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ) :
    SurfaceFundamentalGroupClassics
      (CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon).model := by
  rw [CorePI1.actualCorePiece_as_sourceCut B hc l s z hz N hN hNon]
  exact sourceCut_surfaceClassics B hc l
    (CorePI1.actualBoundaryCut B hc l s z hz N hN hNon) z
    (CorePI1.actualBoundaryCut_point B hc l s z hz N hN hNon)
    (CorePI1.actualBoundaryCut_simple B hc l s z hz N hN hNon)
    (CorePI1.actualBoundaryCut_disjoint B hc l s z hz N hN hNon)

end WP.V5.Stage1.SupportEuler
