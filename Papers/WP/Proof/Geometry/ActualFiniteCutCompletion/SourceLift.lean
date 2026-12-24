import Papers.WP.Proof.Geometry.IntrinsicUniverseLift.Factory
import Papers.WP.Proof.Topology.IntrinsicCompletion.SlotTransport

/-! The genuine normal completion is transported to the ORIGINAL source and
universes. The same quotient projection, physical boundary and ambient point
triangle are retained; no arbitrary high-universe model is shrunk. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.ActualCompletion
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicCompletionGeometry WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.V5.Stage1

lemma mem_liftBoundary (P : BorderedGeometry.{0,0}) (x : P.surface.Point) :
    ULift.up x ∈ intrinsicBoundary (IntrinsicULift.liftBordered.{u,v} P) ↔
      x ∈ intrinsicBoundary P := by
  rw [IntrinsicULift.liftBoundarySet]
  simp only [mem_image,ULift.up_inj,exists_eq_right]

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
local notation "SLB" => CompleteFiniteType.completeBorderedGeometry l.group
  (CoherentLift.source_lift_finite_area B.surface hc l)

/-- Actual metric completion on the sourcePiece of the SAME two native
pieces, with its point map constructed by the two literal ULift isometries. -/
def sourcePieceCompletion (P Q : IntrinsicPiece SLB) (e : SameImageCompletionData P Q) :
    SameImageCompletionData (IntrinsicULift.sourcePiece B hc l P)
      (IntrinsicULift.sourcePiece B hc l Q) where
  point := (IntrinsicULift.pointEquiv.{u} P.model.surface.Point).trans
    (e.point.trans (IntrinsicULift.pointEquiv.{u} Q.model.surface.Point).symm)
  ambient p := by
    change CoherentLift.sourceIsometry B.surface hc l (Q.point (e.point p.down)) =
      CoherentLift.sourceIsometry B.surface hc l (P.point p.down)
    rw [e.ambient]
  boundary p := by
    change ULift.up p.down ∈ intrinsicBoundary (IntrinsicULift.liftBordered.{u,v} P.model) ↔
      ULift.up (e.point p.down) ∈ intrinsicBoundary (IntrinsicULift.liftBordered.{u,v} Q.model)
    rw [mem_liftBoundary,mem_liftBoundary]
    exact e.boundary p.down

lemma sourcePieceCompletion_point_up (P Q : IntrinsicPiece SLB)
    (e : SameImageCompletionData P Q) (p : P.model.surface.Point) :
    (sourcePieceCompletion B hc l P Q e).point (ULift.up p) = ULift.up (e.point p) := rfl

end WP.V5.Stage1.ActualCompletion
