import Papers.WP.Proof.Geometry.HyperbolicQuotientSurface
import Papers.WP.Proof.Topology.StandardOrientableGenus
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-! TYPE-only ordinary compact-subsurface classification candidate.
There is NO inhabitant, no sorry, and no assertion about any figure-eight.
The actual SL quotient is oriented; a genuine embedded compact subsurface
inherits that orientation. Area and finite generation are unrestricted. -/

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups Manifold

namespace WP.V5.Local.ConformalWitness.SubsurfaceClassificationCandidate

/-- Generic classification of any actual compact connected topological
subsurface of any free discrete orientation-preserving hyperbolic quotient.
The caller must genuinely construct the half-space atlas and manifold proof.
The conclusion preserves precisely its intrinsic manifold boundary and gives
an actual homeomorphism to the stock standard orientable polygon model.
This definition is deliberately UNINHABITED pending exact Root review. -/
def CompactSubsurfaceTarget : Prop :=
  ∀ (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (K : Set (WP.Geometry.HyperbolicModel.OrbitSurface Gamma)), IsCompact K →
    ∀ [ConnectedSpace K] [ChartedSpace (EuclideanHalfSpace 2) K],
      IsManifold (𝓡∂ 2) 0 K →
      ∃ g b : ℕ, Nonempty (WP.Topology.StandardOrientable.PairModel K
        (ModelWithCorners.boundary (I := 𝓡∂ 2) K) g b)

end WP.V5.Local.ConformalWitness.SubsurfaceClassificationCandidate
