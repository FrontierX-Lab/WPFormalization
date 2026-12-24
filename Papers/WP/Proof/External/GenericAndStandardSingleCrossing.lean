import Papers.WP.Proof.External.ConformalStandardFirstHandleCrossing
import Papers.WP.Proof.Local.ConformalWitness.IntersectionCandidate.StraightenedLiftCrossing

namespace WP.V5.Local.ConformalWitness.OrdinarySingleCrossing

/-- Straightening preserves the unique transverse crossing of the actual
simple representatives, and the stock one-handle model has its crossing. -/
theorem single_crossing :
    WP.V5.Local.ConformalWitness.IntersectionCandidate.OrdinaryIntersectionTarget :=
  ⟨WP.V5.Local.ConformalWitness.IntersectionCandidate.primitiveSingleCrossing_of_original_lifts,
    WP.V5.Local.ConformalWitness.OrdinaryModelDictionary.first_handle_crossing 1 1 (by decide)⟩

end WP.V5.Local.ConformalWitness.OrdinarySingleCrossing
