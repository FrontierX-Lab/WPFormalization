import Papers.WP.Proof.Local.JointPerimeter.AtFrame
import Papers.WP.Proof.Local.CarrierPartition.Event

/-! The actual source event supplies a presentation of THIS Y whose SAME
constructed carrier obeys the window perimeter bound. No budget, catalogue,
source-cut identity or fibre equality is an input field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
universe u v
namespace WP.V5.JointPerimeter
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.WordClusters WP.V5.Local.TupleAnnular
open WP.V5.Local.ClusterBoundaries WP.V5.Stage1.FinitePrimitive WP.V5.Local.FixedTuple
open WP.V5.Local.SupportEvent WP.V5.Local.SupportConjugation WP.V5.Local.FilledComponent
open WP.V5.Local.CarrierPartition
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))

/-- Any actual physical carrier Y CONTRIBUTING at an actual primitive-tuple
frame has a true B union B² presentation of the SAME Y with whole formal
perimeter at most 2 Lambda0. This is a geometric producer, not a conclusion
stored in SupportingPieceClassics or any WP source record. -/
theorem actual_supported_window_has_bounded_same_piece
    (R : ℝ) (hR : 0≤R) (j : ℕ)
    (a : PrimitiveDeckTuple (sourceGroup B.surface h) j) (x : PSL2)
    (hx : x∈windowFrames (sourceGroup B.surface h) R j a)
    (Y : Set B.surface.Point)
    (hY : physicalWordSupport B hc h (originalSupportingPieces B hc l) Y
      (fun i=>(a.val i : PSL2))) :
    ∃ (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords (fun i=>(a.val i : PSL2))))
      (s : SupportCluster B hc h (shortBasedWords (fun i=>(a.val i : PSL2))) D),
      Y=filledInterior B hc h (shortBasedWords (fun i=>(a.val i : PSL2))) D
        (originalSupportingPieces B hc l) s ∧
      boundaryLength (clusterSupport B hc h (shortBasedWords (fun i=>(a.val i : PSL2))) D
        (originalSupportingPieces B hc l) s.val s.property).piece.boundary≤
        4*R*(2*(j : ℝ)+(2*(j : ℝ))^2) := by
  obtain ⟨D,hd⟩:=hY
  rw [filledImages_word_catalog] at hd
  obtain ⟨s,hs⟩:=hd
  exact ⟨D,s,hs,actual_window_support_perimeter_le B hc h l R hR j a x hx D s⟩

end WP.V5.JointPerimeter
