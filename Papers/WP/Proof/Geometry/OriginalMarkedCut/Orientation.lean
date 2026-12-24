import Papers.WP.Proof.Geometry.OriginalMarkedCut.EndLabels
import Papers.WP.Proof.Geometry.ActualCorePI1.PieceGroupMap

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.OriginalMarkedCut
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable {k n : ℕ} (κ : Fin k→Classes.Primitive l.group) (hi : Function.Injective κ)
  (hs : ∀i,Set.InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀i j,i≠j→Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (β : Fin n≃ParabolicCuspClass l.group)
local notation "HF" => CoherentLift.source_lift_finite_area B.surface hc l
local notation "E" => CoherentLift.sourceIsometry B.surface hc l

local notation "D" => cutData B hc l κ hi hs hd β
local notation "P" a:max => pieceAt B hc l κ hi hs hd β a

theorem pieceAt_region (a : Fin (D).components) :
    WP.External.ShortIntrinsicRegionGeometry.IntrinsicRegionData B (P a) :=
  IntrinsicULift.sourcePiece_region B hc l _ (FiniteCut.MarkedCut.regionAt l.group κ hi hs hd HF β a)

theorem pieceAt_boundaryData (a : Fin (D).components) :
    WP.External.ShortIntrinsicBoundaryGeometry.IntrinsicBoundaryData B (P a) :=
  IntrinsicULift.sourcePiece_boundaryData B hc l _ (FiniteCut.MarkedCut.boundaryDataAt l.group κ hi hs hd HF β a)

/-- Every selected original piece has its TRUE oriented projection on the
ENTIRE closed native lift domain, including every physical boundary point. -/
theorem pieceAt_project (a : Fin (D).components) (x : ℍ) (hx : x∈(P a).model.surface.domain) :
    (P a).point ((P a).model.surface.project x)=B.surface.project x :=
  CorePI1.sourceCutPoint_project B hc l _
    (FiniteCut.MarkedCut.orderedCut_simple l.group κ hs)
    (FiniteCut.MarkedCut.orderedCut_disjoint l.group κ hd) _
    (FiniteCut.GlobalFactory.lift_mem l.group _ _) x hx

end WP.V5.Stage1.OriginalMarkedCut
