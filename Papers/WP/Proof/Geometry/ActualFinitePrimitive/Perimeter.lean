import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Support
import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Totals
import Papers.WP.Proof.Critical.ActualGeodesicNeighborhood.Original
import Papers.WP.Proof.Critical.ActualSurvivingBoundary.Perimeter

/-! Whole formal perimeter for the SAME genuinely constructed support.
Nonempty, connected and nonannular hypotheses are all retained literally. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical BigOperators
namespace WP.V5.Stage1.FinitePrimitive
open Set Finset WP.V5.Local WP.V5.Local.Joint WP.Critical.ShortConfiguration
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortRegularNeighborhoodGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive) (hs : s.Nonempty)
    (hconn : IsPreconnected (carrier B s))
    (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)

/-- Actual RN is obtained inside the already-constructed SAME support;
no desired neighborhood/support containment field is supplied by a caller. -/
theorem originalSupportingPieces_neighborhood :
    ∃ D : NeighborhoodData (catalogueNetwork B hc l s),
      D.region ⊆ ((originalSupportingPieces B hc l).support s hs hconn hNon).piece.point ''
        intrinsicInterior ((originalSupportingPieces B hc l).support s hs hconn hNon).piece.model := by
  apply GeodesicNeighborhood.actual_source_small_neighborhood B hc l (catalogueNetwork B hc l s)
    (catalogueNetwork_axis B hc l s) _
    ((originalSupportingPieces B hc l).support s hs hconn hNon).piece.image_open
  rw [catalogueNetwork_support]
  intro p hp
  obtain ⟨δ, hδ, hpδ⟩ := mem_iUnion₂.mp hp
  exact ((originalSupportingPieces B hc l).support s hs hconn hNon).contains δ hδ hpδ

/-- Every formal side survives, and its complete physical length is bounded
by TWICE the sum of original primitive lengths. No ambient-side deduplication,
RN metric-perimeter claim, area or topology bound is used. -/
theorem originalSupportingPieces_boundaryLength_le :
    boundaryLength ((originalSupportingPieces B hc l).support s hs hconn hNon).piece.boundary ≤
      2 * ∑ δ ∈ s, B.curves.length δ := by
  let N := catalogueNetwork B hc l s
  let : PreconnectedSpace N.support := catalogueNetwork_preconnected B hc l s hconn
  obtain ⟨D, hD⟩ := originalSupportingPieces_neighborhood B hc l s hs hconn hNon
  have h := SurvivingBoundary.actual_boundaryLength_le B hc l s
    (catalogueBasepoint B s hs) (catalogueBasepoint_mem B s hs) N
    (catalogueNetwork_support B hc l s) hNon D hD
  exact h.trans_eq (congrArg (fun t : ℝ => 2 * t) (catalogueNetwork_total_length B hc l s))

end WP.V5.Stage1.FinitePrimitive
