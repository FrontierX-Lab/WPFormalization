import Papers.WP.Proof.Local.PositiveGenusScreenRecord.Budget
import Papers.WP.Proof.Local.PositiveGenusScreen.SameComponent
import Papers.WP.Proof.Topology.ActualFiniteCutGlobalComponentFactory

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical ENNReal Pointwise
namespace WP.V5.Local.ScreenRecord
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.PositiveStarCount WP.V5.Local.PositiveGenusScreen
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.IntersectionCandidate WP.V5.PreassignedCut
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
local instance recordLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance recordLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (SP : SupportingPieceClassics B hc) (Y : CarrierImage B hc SP)

/-- Positive genus of the SAME normalized actual record, not of an
unrelated weak region: original once-crossing axes carried by one lifted
support are put in its true cut group and transported between actual sheets. -/
theorem carrier_record_positive_genus_of_original_pair
    (z : ℍ) (hz : B.surface.project z∈Y.val) (H : Subgroup PSL2)
    (hCarry : H≤(MulAction.stabilizer (Deck (sourceGroup B.surface h))
      (connectedComponentIn (B.surface.project ⁻¹' Y.val) z)).map
        (sourceGroup B.surface h).val.group.subtype)
    (u v : PrimitiveAxis (DeckGroup l.group) univ)
    (hu : (l.equivalence ((deckEquiv l.group).symm u.deck):PSL2)∈H)
    (hv : (l.equivalence ((deckEquiv l.group).symm v.deck):PSL2)∈H)
    (hsu : (FreeLoops.primitiveLoop l.group u).Simple)
    (hsv : (FreeLoops.primitiveLoop l.group v).Simple)
    (hCross : SingleCrossing (FreeLoops.primitiveLoop l.group u) (FreeLoops.primitiveLoop l.group v)) :
    let q:=carrierRecord B hc l beta SP Y
    0<(starDescriptor B hc l beta q).genus q.root := by
  let q:=carrierRecord B hc l beta SP Y
  let kp:=nativeEdges B hc l q.catalogue
  let ki:=nativeEdges_injective B hc l q.catalogue
  let ks:=nativeEdges_simple B hc l q.catalogue q.simple
  let kd:=nativeEdges_disjoint B hc l q.catalogue q.disjoint
  let F:=MarkedCut.orderedCut l.group kp
  let fs:=MarkedCut.orderedCut_simple l.group kp ks
  let fd:=MarkedCut.orderedCut_disjoint l.group kp kd
  let w:=componentPoint B hc l kp ki ks kd beta q.root
  have hw : w∈cutOpen l.group F:=GlobalFactory.lift_mem l.group F _
  let RP:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
  have hrec : RP.point '' intrinsicInterior RP.model=Y.val:=
    (selectedRoot_image B hc l beta SP Y).symm.trans (normalized_image B hc l SP Y)
  have hY : Y.val=sourceImage B hc l F w:=by
    have he:=record_piece_native_image B hc l q.catalogue q.simple q.disjoint beta q.root
    exact hrec.symm.trans (he.trans (sourceImage_eq B hc l F w).symm)
  have hzCut : z∈cutOpen l.group F:=actual_source_image_preimage_subset_cutOpen B hc l F w (hY ▸ hz)
  have huCut : (((deckEquiv l.group).symm u.deck:l.group):SL(2,ℝ))∈pieceGroup l.group F z:=
    original_support_generator_mem_actual_cut B hc h l F w Y.val hY.subset z hz _ (hCarry hu)
  have hvCut : (((deckEquiv l.group).symm v.deck:l.group):SL(2,ℝ))∈pieceGroup l.group F z:=
    original_support_generator_mem_actual_cut B hc h l F w Y.val hY.subset z hz _ (hCarry hv)
  have hzW : OrbitSurface.projection l.group z∈ambientComponentImage l.group F w:=by
    obtain ⟨p,hp,hpz⟩:=(hY ▸ hz : B.surface.project z∈sourceImage B hc l F w)
    have he : p=OrbitSurface.projection l.group z:=
      (sourceIsometry B.surface hc l).injective (hpz.trans (sourceIsometry_projection B.surface hc l z).symm)
    rwa [←he]
  have hImages : ambientComponentImage l.group F z=ambientComponentImage l.group F w:=
    GlobalFactory.ambient_images_eq_of_meet l.group F z w hzCut
      ⟨OrbitSurface.projection l.group z,⟨z,mem_cutComponent l.group F z hzCut,rfl⟩,hzW⟩
  have hg:=actual_same_image_cut_positive_genus l.group F F z w hzCut hw
    (source_lift_finite_area B.surface hc l) fs fd fs fd hImages u v huCut hvCut hsu hsv hCross
  exact hg

end WP.V5.Local.ScreenRecord
