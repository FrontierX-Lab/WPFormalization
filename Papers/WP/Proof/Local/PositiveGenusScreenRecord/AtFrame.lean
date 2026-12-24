import Papers.WP.Proof.Local.PositiveGenusScreenRecord.PositiveRoot
import Papers.WP.Proof.Local.PositiveGenusStarCount.Carriers
import Papers.WP.Proof.Local.PositiveGenusFramePair.Support
import Papers.WP.Proof.Local.CarrierPartition.Event

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical ENNReal Pointwise
namespace WP.V5.Local.ScreenRecord
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local.FixedTuple WP.V5.Local.TupleAnnular
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Local.SupportEvent WP.V5.Local.CarrierPartition WP.V5.Local.BasedCarrier WP.V5.Local.FramePair
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.TupleIntegral
open WP.V5.Local.PositiveStarCount WP.V5.BoundedCodes
open WP.V5.Stage1.JointTopology WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicCusps

/-- Chosen before every surface, topology, actual screen and root frame. -/
def screenTypeCap (N : ℕ) : ℕ:=eulerCap (80*(N:ℝ))+2

/-- An original screen at ANY actual source frame supplies an element of the
SAME normalized positive-record carrier family used in the counting theorem.
All budgets and root genus are produced internally, with a normal arbitrary
qualitative creator SP. No assumed native genus or H=K shortcut remains. -/
theorem actual_screen_has_bounded_positive_carrier_record
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
    {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) (SP : SupportingPieceClassics B hc)
    (x : PSL2) (N : ℕ) (hScreen : alternatingPair (reframedSurface (sourceGroup B.surface h) x) N) :
    ∃(Y : PositiveCarriers B hc l beta SP (screenTypeCap N) (screenTypeCap N) (80*(N:ℝ)))
      (a : PrimitiveDeckTuple (sourceGroup B.surface h) 2),
      x∈windowFrames (sourceGroup B.surface h) (N:ℝ) 2 a ∧
      physicalWordSupport B hc h SP Y.val.val (fun i=>(a.val i:PSL2)) := by
  let :=source_lift_discrete B.surface l
  let :=source_lift_free B.surface l
  obtain ⟨P,a,D,s,z,u,hwindow,hz,hCarry,hCross,hu,hPhysical,_hgen,hArea,hPer,_hNE,_hType⟩:=
    actual_screen_has_bounded_positive_genus_support B hc h l x N hScreen
  let Y0:=filledInterior B hc h (shortBasedWords (fun i=>(a.val i:PSL2))) D P s
  have hp : physicalWordSupport B hc h SP Y0 (fun i=>(a.val i:PSL2)):=hPhysical SP
  let Y : CarrierImage B hc SP:=⟨Y0,physicalWordSupport_mem_allFilledImages B hc h SP Y0 _ hp⟩
  let Q:=clusterSupport B hc h (shortBasedWords (fun i=>(a.val i:PSL2))) D P s.val s.property
  have hY : Q.piece.point '' intrinsicInterior Q.piece.model=Y.val:=rfl
  have hb:=carrier_record_bounds_of_realization B hc l beta SP Y Q.piece Q.region Q.boundary
    hY (80*(N:ℝ)) (80*(N:ℝ)) hArea hPer
  have hMember (i : Fin 2) : (l.equivalence
      ((WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.deckEquiv l.group).symm (u i).deck):PSL2)∈
      tupleGeneratedGroup (fun i=>(a.val i:PSL2)) := by
    change (axisEndpoint (sourceGroup B.surface h) l (u i):PSL2)∈_
    rw [(hu i).1]
    exact tuple_atom_mem (fun i=>(a.val i:PSL2)) i
  have hg:=carrier_record_positive_genus_of_original_pair B hc h l beta SP Y z hz
    (tupleGeneratedGroup (fun i=>(a.val i:PSL2))) hCarry (u 0) (u 1) (hMember 0) (hMember 1)
    (hu 0).2.1 (hu 1).2.1 hCross
  have hBound : PositiveBound B hc l beta (screenTypeCap N) (screenTypeCap N) (80*(N:ℝ))
      (carrierRecord B hc l beta SP Y):=⟨hb.1,hb.2.1,hg,hb.2.2.1,hb.2.2.2⟩
  exact ⟨⟨Y,hBound⟩,a,hwindow,hp⟩

end WP.V5.Local.ScreenRecord
