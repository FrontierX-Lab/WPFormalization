import Papers.WP.Proof.Local.FiniteCutCoreDictionary.Coordinates

/-! The actual native coordinate producer has the literal identity gauge.
Equality transports preserve that coordinate; no new realization field or
choice of a result satisfying requested bounds is introduced. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.ReindexedCut
open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BorderedSource WP.V5.Stage1.CoherentLift WP.V5.CutCoreDictionary
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance coordLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance coordLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable (F:Finset (Classes.Primitive l.group))
  (hs:∀c∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd:∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z:ℍ) (hz:z∈FiniteCut.cutOpen l.group F)

theorem native_coordinate_one : (nativeCutCoreCoordinates B hc h l F hs hd z hz).coordinate=1:=rfl

theorem transported_coordinate {S:QuotientSurface.{u}} {Gamma Delta:SurfaceGroup}
    (C:CoreCoordinateRealization S Gamma) (he:Gamma=Delta) :
    (he ▸ C : CoreCoordinateRealization S Delta).coordinate=C.coordinate:=by
  cases he
  rfl
end WP.V5.ReindexedCut
