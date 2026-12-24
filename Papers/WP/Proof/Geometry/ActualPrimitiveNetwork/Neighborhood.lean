import Papers.WP.Proof.Geometry.ActualPrimitiveNetwork.Support
import Papers.WP.Proof.Critical.ActualGeodesicNeighborhood.Original

/-! The original nonsimple graph supplies the normal hypotheses of the ONE
previously approved arbitrarily-small geodesic RN source. -/
noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.PrimitiveNetwork
open Set WP.V5.Local WP.V5.Local.Joint WP.Critical.ShortConfiguration
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortRegularNeighborhoodGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface)) (γ : B.curves.Primitive)

/-- Arbitrarily-small actual RN for every original primitive curve, including
nonsimple ones. Root, trace and original parameter/period stay fixed. -/
theorem actualPrimitiveNetwork_small_neighborhood
    (U : Set B.surface.Point) (hU : IsOpen U) (htrace : B.curves.trace γ ⊆ U) :
    ∃ D : NeighborhoodData (actualPrimitiveNetwork B hc l γ), D.region ⊆ U := by
  apply GeodesicNeighborhood.actual_source_small_neighborhood B hc l
    (actualPrimitiveNetwork B hc l γ) (actualPrimitiveNetwork_axis B hc l γ) U hU
  rw [actualPrimitiveNetwork_support]
  exact htrace

/-- No caller supplies a neighborhood inside a desired support: that SAME
support is now genuinely constructed and its containing open interior is
used as the ordinary RN open neighborhood. -/
theorem actualNonsimpleSupport_neighborhood (hns : ¬SimpleTrace B γ) :
    ∃ D : NeighborhoodData (actualPrimitiveNetwork B hc l γ),
      D.region ⊆ (actualNonsimpleSupport B hc l γ hns).piece.point ''
        intrinsicInterior (actualNonsimpleSupport B hc l γ hns).piece.model :=
  actualPrimitiveNetwork_small_neighborhood B hc l γ _
    (actualNonsimpleSupport B hc l γ hns).piece.image_open
    ((actualNonsimpleSupport B hc l γ hns).contains γ (Finset.mem_singleton_self γ))

end WP.V5.Stage1.PrimitiveNetwork
