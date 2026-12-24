import Papers.WP.Proof.Local.ConformalWitness.IntersectionCandidate.C0Crossing
import Papers.WP.Proof.Local.ConformalWitness.NonseparatingCurves.CanonicalCircles
import Papers.WP.Proof.Geometry.HyperbolicSimpleGeodesic

/-! UNINHABITED ordinary candidates. No original K/E, genus phase, finite
screen, occurrence Borel, positive area or new leaf appears here. -/

noncomputable section
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.IntersectionCandidate

open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Local.ConformalWitness.NonseparatingCurves

/-- Generic one-intersection consequence of the C0 bigon criterion and minimal
position of distinct simple geodesics. No finite generation/area assumption. -/
def PrimitiveSingleCrossingTarget : Prop :=
  ∀ (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (f g : ClosedLoop (OrbitSurface Gamma)) (u v : PrimitiveAxis (DeckGroup Gamma) univ),
    f.Simple → g.Simple → SingleCrossing f g →
    (FreeLoops.primitiveLoop Gamma u).Simple → (FreeLoops.primitiveLoop Gamma v).Simple →
    (FreeLoops.primitiveLoop Gamma u).FreelyHomotopic f →
    (FreeLoops.primitiveLoop Gamma v).FreelyHomotopic g →
    SingleCrossing (FreeLoops.primitiveLoop Gamma u) (FreeLoops.primitiveLoop Gamma v)

/-- ONLY the original STATIC commutator-polygon basis, not an actual embedded
handle K/E: its two canonical circles cross at their common original vertex. -/
def StandardHandleCrossingTarget : Prop :=
  CrossAt loopA.trace loopB.trace
    (WP.Topology.CanonicalOrientableEuler.vertex 1 1 (Or.inl le_rfl) none)

/-- Proposed combined ordinary scope. Deliberately NO inhabitant. -/
def OrdinaryIntersectionTarget : Prop :=
  PrimitiveSingleCrossingTarget ∧ StandardHandleCrossingTarget

end WP.V5.Local.ConformalWitness.IntersectionCandidate
