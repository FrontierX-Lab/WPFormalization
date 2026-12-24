import Papers.WP.Proof.Geometry.ActualPrimitiveNetwork.Source
import Papers.WP.Proof.Geometry.ActualPrimitiveNetwork.PeriodicNetwork
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualEdges

/-! The original actual primitive geodesic, including nonsimple ones, now
supplies a genuine finite geodesic network. No count or topology bound is an
input and no uniformly bounded self-intersection count is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical BigOperators
namespace WP.V5.Stage1.PrimitiveNetwork
open Set WP.V5.Local WP.V5.Local.Joint WP.Critical.ShortConfiguration
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface)) (γ : B.curves.Primitive)

/-- Actual self-crossing parameters are exactly the generic periodic
subdivision parameters; there is no surrogate curve or phase. -/
theorem badParameters_eq_sourceCrossings :
    badParameters (curveParam B γ) (B.curves.length γ) =
      sourceCrossingParameters B.surface B.curves γ := by
  ext s
  exact (mem_sourceCrossingParameters B.surface B.curves γ s).symm

include hc l

/-- The period subdivision is finite for the original actual source curve. -/
theorem actual_badParameters_finite :
    (badParameters (curveParam B γ) (B.curves.length γ)).Finite := by
  rw [badParameters_eq_sourceCrossings]
  exact sourceCrossingParameters_finite B.surface B.curves hc l γ

def actualPrimitiveNetwork : EmbeddedNetwork.{u,0} B.surface.Point :=
  periodicNetwork (curveParam B γ) (B.curves.length γ) (B.curves.representative γ).period_pos
    (curveParam_periodic B γ) (curveParam_lipschitz B γ) (actual_badParameters_finite B hc l γ)

/-- Exact original physical geodesic trace, with no simplicity premise. -/
theorem actualPrimitiveNetwork_support :
    (actualPrimitiveNetwork B hc l γ).support = B.curves.trace γ := by
  exact (periodicNetwork_support (curveParam B γ) (B.curves.length γ)
    (B.curves.representative γ).period_pos (curveParam_periodic B γ)
    (curveParam_lipschitz B γ) (actual_badParameters_finite B hc l γ)).trans
      (Set.range_comp B.surface.project (B.curves.representative γ).axis)

/-- The genuine network counts the original physical primitive length once. -/
theorem actualPrimitiveNetwork_total_length :
    (∑ e : (actualPrimitiveNetwork B hc l γ).Edge,
      ((actualPrimitiveNetwork B hc l γ).finish e - (actualPrimitiveNetwork B hc l γ).start e)) =
      B.curves.length γ :=
  periodicNetwork_total_length (curveParam B γ) (B.curves.length γ)
    (B.curves.representative γ).period_pos (curveParam_periodic B γ)
    (curveParam_lipschitz B γ) (actual_badParameters_finite B hc l γ)

/-- The literal actual complete source axis supplies every original edge. -/
theorem actualPrimitiveNetwork_axis :
    ∀ e : (actualPrimitiveNetwork B hc l γ).Edge, ∃ a : ℝ → ℍ, Isometry a ∧
      ∀ t, (actualPrimitiveNetwork B hc l γ).curve e t = B.surface.project (a t) := by
  intro e
  exact ⟨(B.curves.representative γ).axis, (B.curves.representative γ).isometry, fun _ => rfl⟩

end WP.V5.Stage1.PrimitiveNetwork
