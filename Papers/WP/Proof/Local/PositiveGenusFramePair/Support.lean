import Papers.WP.Proof.Local.PositiveGenusFramePair.CarrierGenus
import Papers.WP.Proof.Local.SupportCreator.Images

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Local.FramePair
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FixedTuple WP.V5.Local.TupleAnnular
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent WP.V5.Local.BasedCarrier
open WP.V5.Stage1 WP.V5.Stage1.FinitePrimitive WP.V5.Local.PositiveGenusScreen
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.IntersectionCandidate
open WP.V5.Local.SupportEvent WP.V5.Local.SupportConjugation WP.V5.SupportCreator
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.External.ShortLoopStraighteningGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface))
local instance supportLiftDiscrete : DiscreteTopology l.group:=CoherentLift.source_lift_discrete B.surface l
local instance supportLiftFree : IsCancelSMul l.group ℍ:=CoherentLift.source_lift_free B.surface l

/-- The ORIGINAL alternating screen seen at an actual source frame produces
ONE genuine original joint-word carrier with POSITIVE geometric genus and
bounded area/perimeter/type, carried by the SAME actual two primitive entries.
All raw support data are existential; no desired genus/budget/recording field
or unrealized C3 is an incoming assumption. -/
theorem actual_screen_has_bounded_positive_genus_support (x : PSL2) (n : ℕ)
    (hScreen : alternatingPair (WP.V5.Local.TupleIntegral.reframedSurface (sourceGroup B.surface h) x) n) :
    ∃(P : SupportingPieceClassics B hc) (a : PrimitiveDeckTuple (sourceGroup B.surface h) 2)
      (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords (fun i=>(a.val i:PSL2))))
      (s : SupportCluster B hc h (shortBasedWords (fun i=>(a.val i:PSL2))) D) (z : ℍ)
      (u : Fin 2→PrimitiveAxis (DeckGroup l.group) univ),
      let Q:=clusterSupport B hc h (shortBasedWords (fun i=>(a.val i:PSL2))) D P s.val s.property
      x∈windowFrames (sourceGroup B.surface h) (n:ℝ) 2 a ∧
      z∈liftedInterior B hc h (shortBasedWords (fun i=>(a.val i:PSL2))) D P s ∧
      tupleGeneratedGroup (fun i=>(a.val i:PSL2))≤
        (liftedSupportStabilizer B hc h (shortBasedWords (fun i=>(a.val i:PSL2))) D P s z).map
          (sourceGroup B.surface h).val.group.subtype ∧
      SingleCrossing (FreeLoops.primitiveLoop l.group (u 0)) (FreeLoops.primitiveLoop l.group (u 1)) ∧
      (∀i,axisEndpoint (sourceGroup B.surface h) l (u i)=a.val i ∧
        (FreeLoops.primitiveLoop l.group (u i)).Simple ∧ (u i).period≤(n:ℝ)) ∧
      (∀P' : SupportingPieceClassics B hc,physicalWordSupport B hc h P'
        (filledInterior B hc h (shortBasedWords (fun i=>(a.val i:PSL2))) D P s) (fun i=>(a.val i:PSL2))) ∧
      0<Q.piece.model.genus ∧ Q.piece.model.surface.area univ≤ENNReal.ofReal (80*(n:ℝ)) ∧
      boundaryLength Q.piece.boundary≤80*(n:ℝ) ∧ 0<Q.piece.model.negativeEuler ∧
      2*Q.piece.model.genus+Q.piece.model.cusps+Q.piece.model.boundaries≤
        Nat.ceil (max (80*(n:ℝ)) 0/(2*Real.pi))+2 := by
  let Gamma:=sourceGroup B.surface h
  obtain ⟨a,hwindow,hNC,u,hCross,hu⟩:=actual_screen_has_noncyclic_primitive_window_tuple Gamma l x n hScreen
  let W:=shortBasedWords (fun i=>(a.val i:PSL2))
  obtain ⟨D⟩:=exists_wordRootFamily Gamma W (shortBasedWords_mem_group _ _ (fun i=>(a.val i).property))
  let P:=originalSupportingPieces B hc l
  obtain ⟨s,z,hz,hCarry⟩:=noncyclic_tuple_has_actual_filled_carrier B hc h P
    (fun i=>(a.val i:PSL2)) (fun i=>(a.val i).property) D hNC
  let Q:=clusterSupport B hc h W D P s.val s.property
  have hMembers (i : Fin 2) :
      (l.equivalence ((WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.deckEquiv l.group).symm (u i).deck):PSL2)∈
        (liftedSupportStabilizer B hc h W D P s z).map Gamma.val.group.subtype := by
    change (axisEndpoint Gamma l (u i):PSL2)∈_
    rw [(hu i).1]
    exact hCarry (tuple_atom_mem (fun i=>(a.val i:PSL2)) i)
  have hgen : 0<Q.piece.model.genus:=constructed_cluster_positive_genus_of_carried_pair B hc h l W D s z hz u
    hMembers (fun i=>(hu i).2.1) hCross
  have hshort (i : Fin 2) : dist (x • UpperHalfPlane.I) ((a.val i:PSL2) • (x • UpperHalfPlane.I))≤(n:ℝ):=by
    rw [WP.V5.Local.FunnelConfinement.displacement_frame_basepoint]
    exact hwindow i
  have hb:=WP.V5.NativeRootBudget.actual_tuple_cluster_budget_at B hc h l
    (fun i=>(a.val i:PSL2)) D (x • UpperHalfPlane.I) (n:ℝ) (Nat.cast_nonneg n) hshort s
  change Q.piece.model.surface.area univ≤ENNReal.ofReal (4*(n:ℝ)*(2*(2:ℝ)+(2*(2:ℝ))^2)) ∧
      boundaryLength Q.piece.boundary≤4*(n:ℝ)*(2*(2:ℝ)+(2*(2:ℝ))^2) ∧ 0<Q.piece.model.negativeEuler ∧
      2*Q.piece.model.genus+Q.piece.model.cusps+Q.piece.model.boundaries≤
        Nat.ceil (max (4*(n:ℝ)*(2*(2:ℝ)+(2*(2:ℝ))^2)) 0/(2*Real.pi))+2 at hb
  have hL : 4*(n:ℝ)*(2*(2:ℝ)+(2*(2:ℝ))^2)=80*(n:ℝ):=by ring
  rw [hL] at hb
  have hPhysical : physicalWordSupport B hc h P (filledInterior B hc h W D P s)
      (fun i=>(a.val i:PSL2)):=by
    refine ⟨D,?_⟩
    rw [filledImages_word_catalog]
    exact ⟨s,rfl⟩
  have hPhysicalAll (P' : SupportingPieceClassics B hc) : physicalWordSupport B hc h P'
      (filledInterior B hc h W D P s) (fun i=>(a.val i:PSL2)):=by
    rw [physicalWordSupport_creator_iff B hc h P' P]
    exact hPhysical
  exact ⟨P,a,D,s,z,u,hwindow,hz,hCarry,hCross,hu,hPhysicalAll,hgen,hb⟩

end WP.V5.Local.FramePair
