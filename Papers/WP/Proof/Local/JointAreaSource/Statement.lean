import Papers.WP.Proof.Local.CyclicSupport.Classification
import Papers.WP.Proof.Local.CarrierPartition.Unique
import Papers.WP.Proof.Local.RootClosed.Reference
import Papers.WP.Proof.Local.JointPerimeter.AtFrame
import Papers.WP.Proof.Local.JointCarrierTopology.Support

noncomputable section
set_option autoImplicit false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.JointAreaSource
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Local.SupportEvent WP.V5.Local.CyclicSupport WP.V5.Local.CutTree
open WP.V5.Local.FullWordCut WP.V5.Local.SupportCut WP.V5.Local.TupleAnnular
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry

/-- Full source-facing Lemma W.2 target, with EXISTENTIAL ordinary raw
support/root data. No computed classical creator is buried in its TYPE.
H is INCLUDED in one actual covering stabilizer; equality is deliberately
not asserted, since a nonsimple primitive can generate a cyclic H with a
nonannular carrier. All positive-order, elementary and sharp quantitative
clauses are explicit. Root-closed/primitivity consequences are recorded on
the same actual lifted carrier, not an independently selected subgroup.
This Prop alone asserts neither an inhabitant nor a proof. -/
def FullSourceW2
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (j : ℕ) (R : ℝ) (a : Fin j → PSL2) : Prop :=
  (ElementarySupport B hc h (tupleGeneratedGroup a) ∧ j ≤ 2) ∨
  ∃ (P : SupportingPieceClassics B hc)
    (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (s : SupportCluster B hc h (shortBasedWords a) D) (z0 : ℍ),
    let Q := clusterSupport B hc h (shortBasedWords a) D P s.val s.property
    let Y := filledInterior B hc h (shortBasedWords a) D P s
    let K := liftedSupportStabilizer B hc h (shortBasedWords a) D P s z0
    let Lambda0 := 2*R*(2*(j : ℝ)+(2*(j : ℝ))^2)
    IsConnected Y ∧
    z0 ∈ liftedInterior B hc h (shortBasedWords a) D P s ∧
    tupleGeneratedGroup a ≤ K.map (sourceGroup B.surface h).val.group.subtype ∧
    (∀ t : SupportCluster B hc h (shortBasedWords a) D, t=s) ∧
    fullCutClasses B hc h (shortBasedWords a) D P = boundaryClasses Q.piece ∧
    (∀ (P' : SupportingPieceClassics B hc) (Z : Set B.surface.Point),
      physicalWordSupport B hc h P' Z a ↔ Z=Y) ∧
    (∀ (Z : IntrinsicPiece B) (_RG : IntrinsicRegionData B Z) (_BD : IntrinsicBoundaryData B Z)
      (v : Vertex (sourceGroup B.surface h) (boundaryAxes Z h)),
      (componentRegion (sourceGroup B.surface h) (boundaryAxes Z h) v ∩
        B.surface.project ⁻¹' (Z.point '' intrinsicInterior Z.model)).Nonempty →
      tupleGeneratedGroup a ≤ (componentStabilizer (sourceGroup B.surface h) (boundaryAxes Z h) v).map
        (sourceGroup B.surface h).val.group.subtype →
      Y ⊆ Z.point '' intrinsicInterior Z.model) ∧
    (∀ (b : Deck (sourceGroup B.surface h)) (m : ℕ), 0 < m → b ^ m ∈ K → b ∈ K) ∧
    (∀ b : K, WP.V5.Local.RootClosed.Primitive b ↔
      IsPrimitiveIn (sourceGroup B.surface h).val.group ((b : Deck (sourceGroup B.surface h)) : PSL2)) ∧
    Q.piece.model.surface.area univ ≤ ENNReal.ofReal (2*Lambda0) ∧
    boundaryLength Q.piece.boundary ≤ 2*Lambda0 ∧
    0 < Q.piece.model.negativeEuler ∧
    2*Q.piece.model.genus+Q.piece.model.cusps+Q.piece.model.boundaries ≤
      Nat.ceil (max (2*Lambda0) 0/(2*Real.pi))+2

end WP.V5.Stage1.JointAreaSource
