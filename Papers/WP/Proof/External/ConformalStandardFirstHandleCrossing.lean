import Papers.WP.Proof.External.ConformalStandardPlanarParity
import Papers.WP.Proof.Local.ConformalWitness.ModelDictionaryCandidate.ActualFirstHandleCrossing

/-! ONE exact approved ordinary B leaf. Root approval1a7bb9175a123299...
Literal static canonical commutator first-handle vertex-star from Gallier
printed88--91 and the exact C0 finite-sector dictionary. This does NOT
supply a global half-atlas or an actual embedded compact handle. -/

namespace WP.V5.Local.ConformalWitness.OrdinaryModelDictionary

/-- The literal first-handle arcs have the required C0 crossing chart at their common vertex. -/
theorem first_handle_crossing :
    WP.V5.Local.ConformalWitness.ModelDictionaryCandidate.StandardFirstHandleCrossingTarget :=
  WP.Topology.CanonicalOrientableBoundary.stockFirstHandle_crossAt

end WP.V5.Local.ConformalWitness.OrdinaryModelDictionary
