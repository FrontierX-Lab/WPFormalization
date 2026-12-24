import Papers.WP.Proof.Local.CyclicSupport.Carrier
import Papers.WP.Proof.Local.CarrierMinimality.Minimality

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.CyclicSupport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FullWordCut
open WP.V5.Local.SupportCut WP.V5.Local.CutTree WP.V5.Local.FilledComponent WP.V5.Local.TupleAnnular
open WP.V5.Local.CarrierMinimality
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
  (P : SupportingPieceClassics B hc)

/-- The cyclic nonsimple branch has an actual based carrier minimal among
all genuine geometric competitors. Its single-geodesic support is obtained
from the real catalog, not from a freely supplied cyclic carrier. -/
theorem cyclic_tuple_nonsimple_minimal_carrier {j : ℕ} (a : Fin j → PSL2) (hj : 0 < j)
    (ha : ∀ i, IsPrimitiveIn (sourceGroup B.surface h).val.group (a i))
    (hcyc : IsCyclic (tupleGeneratedGroup a))
    (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (w0 : axialWords (shortBasedWords a))
    (hNS : ¬SimpleTrace B (closedWordClass B.surface hc h B.curves (shortBasedWords a) D w0)) :
    ∃ (s : SupportCluster B hc h (shortBasedWords a) D)
      (v : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P)),
      (tupleGeneratedGroup a ≤ (componentStabilizer (sourceGroup B.surface h)
        (fullCutAxes B hc h (shortBasedWords a) D P) v).map (sourceGroup B.surface h).val.group.subtype) ∧
      (componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P) v ∩
        liftedInterior B hc h (shortBasedWords a) D P s).Nonempty ∧
      (∀ (Z : IntrinsicPiece B) (_RG : IntrinsicRegionData B Z) (_BD : IntrinsicBoundaryData B Z)
        (c : Vertex (sourceGroup B.surface h) (boundaryAxes Z h)),
        (componentRegion (sourceGroup B.surface h) (boundaryAxes Z h) c ∩
          B.surface.project ⁻¹' (Z.point '' intrinsicInterior Z.model)).Nonempty →
        tupleGeneratedGroup a ≤ (componentStabilizer (sourceGroup B.surface h) (boundaryAxes Z h) c).map
          (sourceGroup B.surface h).val.group.subtype →
        filledInterior B hc h (shortBasedWords a) D P s ⊆ Z.point '' intrinsicInterior Z.model) := by
  obtain ⟨s,v,hCarry,hMeet,hCut⟩ := cyclic_tuple_nonsimple_actual_carrier B hc h P a hj ha hcyc D w0 hNS
  refine ⟨s,v,hCarry,hMeet,?_⟩
  intro Z RG BD c hmeet hCarried
  exact support_minimal_of_based_tuple_carried B hc h a D P Z RG BD c hmeet hCarried s

end WP.V5.Local.CyclicSupport
