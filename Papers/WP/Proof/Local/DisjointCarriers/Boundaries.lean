import Papers.WP.Proof.Local.DisjointCarriers.Interior
import Papers.WP.Proof.Local.CutSimplicity.BoundaryPairs

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.Stage1.DisjointCarriers
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation WP.V5.Local.CutSimplicity
open WP.V5.Stage1.CoherentLift WP.V5.CarrierRootedCut WP.V5.CarrierCut
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
  (P Q : SupportingPieceClassics B hc)

/-- ALL physical boundary classes of arbitrary disjoint original carriers
are cross-disjoint unless the classes are literally equal. Shared seams
are retained as equality, not excluded by a stronger disjointness premise. -/
theorem normalized_carrier_boundaries_cross_disjoint (Y : CarrierImage B hc P)
    (Z : CarrierImage B hc Q) (hYZ : Disjoint Y.val Z.val)
    (gamma delta : B.curves.Primitive)
    (hg : gamma∈boundaryCatalogue B (normalizedPiece B hc l P Y))
    (hd : delta∈boundaryCatalogue B (normalizedPiece B hc l Q Z)) (hne : gamma≠delta) :
    Disjoint (B.curves.trace gamma) (B.curves.trace delta):=by
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hg
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hd
  have hDis : Disjoint
      ((normalizedPiece B hc l P Y).point '' intrinsicInterior (normalizedPiece B hc l P Y).model)
      ((normalizedPiece B hc l Q Z).point '' intrinsicInterior (normalizedPiece B hc l Q Z).model):=by
    rw [normalized_image,normalized_image]
    exact hYZ
  exact disjoint_piece_boundaries B hc _ _ (normalizedRegion B hc l P Y)
    (normalizedRegion B hc l Q Z) hDis i j hne

/-- The ORIGINAL full boundary catalogues produce ONE true simple union
catalogue. No same-carrier or pairwise boundary-disjointness assumption is added. -/
theorem disjoint_carrier_union_catalogue_simple (Y : CarrierImage B hc P)
    (Z : CarrierImage B hc Q) (gamma : B.curves.Primitive)
    (hg : gamma∈boundaryCatalogue B (normalizedPiece B hc l P Y)∪
      boundaryCatalogue B (normalizedPiece B hc l Q Z)) : SimpleTrace B gamma:=by
  rcases Finset.mem_union.mp hg with hY|hZ
  · exact boundaryCatalogue_simple B _ gamma hY
  · exact boundaryCatalogue_simple B _ gamma hZ

/-- A genuine simple/disjoint union cut, allowing equal ambient boundary
classes to be deduplicated while both original formal sides survive. -/
theorem disjoint_carrier_union_catalogue_disjoint (Y : CarrierImage B hc P)
    (Z : CarrierImage B hc Q) (hYZ : Disjoint Y.val Z.val)
    (gamma delta : B.curves.Primitive)
    (hg : gamma∈boundaryCatalogue B (normalizedPiece B hc l P Y)∪
      boundaryCatalogue B (normalizedPiece B hc l Q Z))
    (hd : delta∈boundaryCatalogue B (normalizedPiece B hc l P Y)∪
      boundaryCatalogue B (normalizedPiece B hc l Q Z)) (hne : gamma≠delta) :
    Disjoint (B.curves.trace gamma) (B.curves.trace delta):=by
  rcases Finset.mem_union.mp hg with hY|hZ <;> rcases Finset.mem_union.mp hd with kY|kZ
  · exact boundaryCatalogue_disjoint B _ (normalizedBoundary B hc l P Y) gamma delta hY kY hne
  · exact normalized_carrier_boundaries_cross_disjoint B hc l P Q Y Z hYZ gamma delta hY kZ hne
  · exact (normalized_carrier_boundaries_cross_disjoint B hc l P Q Y Z hYZ delta gamma kY hZ hne.symm).symm
  · exact boundaryCatalogue_disjoint B _ (normalizedBoundary B hc l Q Z) gamma delta hZ kZ hne

end WP.V5.Stage1.DisjointCarriers
