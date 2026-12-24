import Papers.WP.Proof.Topology.StandardOrientableModel
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-! UNINHABITED ordinary stock-model C0 atlas candidate. No actual K/Γ,
embedding/frontier/collar or positive-genus witness appears here. -/

noncomputable section
open scoped Manifold

namespace WP.V5.Local.ConformalWitness.StandardModelAtlasCandidate

/-- A true C0 half-atlas on EACH original standard model/topology, with its
exact original intrinsic boundary. The exceptional(0,0) model is literally
SphereRepresentative, whose original boundary is empty; it is NOT the empty
polygon-word quotient. No caller triangulation, atlas or boundary conclusion
is assumed. This specification deliberately has NO inhabitant theorem. -/
def StandardModelHalfAtlasTarget : Prop :=
  ∀ p b : ℕ,
    ∃ C : ChartedSpace (EuclideanHalfSpace 2) (WP.Topology.StandardOrientable.model p b),
      letI := C
      IsManifold (𝓡∂ 2) 0 (WP.Topology.StandardOrientable.model p b) ∧
        ModelWithCorners.boundary (I := 𝓡∂ 2) (WP.Topology.StandardOrientable.model p b) =
          WP.Topology.StandardOrientable.boundary p b

end WP.V5.Local.ConformalWitness.StandardModelAtlasCandidate
