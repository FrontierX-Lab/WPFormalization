import Papers.WP.Proof.Local.SupportCreator.Images
import Papers.WP.Proof.Local.JointPerimeter.PhysicalSupport

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
universe u v
namespace WP.V5.SupportCreator
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Local.SupportConjugation WP.V5.Local.SupportEvent WP.V5.Local.CarrierPartition
open WP.V5.Local.FixedTuple WP.V5.Local.TupleAnnular WP.V5.Stage1.FinitePrimitive
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))

/-- An actual bounded physical presentation, using the ONE genuinely
constructed support creator. This is an output property, never a source field.
The complete Href frame measure is not required finite. -/
def BoundedSupportImage (R : ℝ) (j : ℕ) (Y : Set B.surface.Point) : Prop :=
  ∃ (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (s : SupportCluster B hc h W D),
    Y=filledInterior B hc h W D (originalSupportingPieces B hc l) s ∧
    boundaryLength (clusterSupport B hc h W D (originalSupportingPieces B hc l)
      s.val s.property).piece.boundary≤4*R*(2*(j : ℝ)+(2*(j : ℝ))^2)

/-- The actual original tuple event for ANY normal support creator produces
a bounded presentation of the SAME Y under the constructed creator. No
perimeter equality between two independent catalogues is assumed. -/
theorem supported_window_bounded_any_creator
    (P : SupportingPieceClassics B hc) (R : ℝ) (hR : 0≤R) (j : ℕ)
    (a : PrimitiveDeckTuple (sourceGroup B.surface h) j) (x : PSL2)
    (hx : x∈windowFrames (sourceGroup B.surface h) R j a) (Y : Set B.surface.Point)
    (hY : physicalWordSupport B hc h P Y (fun i=>(a.val i : PSL2))) :
    BoundedSupportImage B hc h l R j Y := by
  have hY':=(physicalWordSupport_creator_iff B hc h P (originalSupportingPieces B hc l) Y _).mp hY
  obtain ⟨D,s,hs,hp⟩:=WP.V5.JointPerimeter.actual_supported_window_has_bounded_same_piece
    B hc h l R hR j a x hx Y hY'
  exact ⟨shortBasedWords (fun i=>(a.val i : PSL2)),D,s,hs,hp⟩

/-- Exact equality of the ORIGINAL physical tuple subsets. It precedes and
justifies subsequent signed and NN orbital transports across creators. -/
theorem ambientPhysicalTupleSubset_creator_eq (P Q : SupportingPieceClassics B hc)
    (Y : Set B.surface.Point) (j : ℕ) :
    ambientPhysicalTupleSubset B hc h P Y j=ambientPhysicalTupleSubset B hc h Q Y j := by
  ext a
  exact physicalWordSupport_creator_iff B hc h P Q Y _

end WP.V5.SupportCreator
