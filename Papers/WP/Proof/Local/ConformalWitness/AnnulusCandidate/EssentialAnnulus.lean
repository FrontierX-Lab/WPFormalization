import Papers.WP.Proof.Geometry.HyperbolicLoops
import Papers.WP.Proof.Topology.Annulus.ClosedLoopClasses
import Papers.WP.Proof.External.ShortLoopStraighteningGeometry

/-! UNINHABITED ordinary annulus candidate. No original peripheral, positive-
length, geometry-screen, probabilistic conclusion or new leaf is supplied. -/

noncomputable section
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.AnnulusCandidate

open WP.External.ShortLoopStraighteningGeometry
open WP.Topology.SimpleLoopPrimitive

/-- Two disjoint essential simple C0 circles in the SAME arbitrary discrete/
free real-SL quotient bound a genuine compact embedded annulus. The existing
record keeps the original first parametrization and an arbitrary actual
homeomorphism of the second circle. Deliberately no inhabitant. -/
def EssentialAnnulusTarget : Prop :=
  ∀ (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (f g : ClosedLoop (WP.Geometry.HyperbolicModel.OrbitSurface Gamma)),
    f.Simple → g.Simple → basedClass f ≠ 1 →
      f.UnorientedFreelyHomotopic g → Disjoint f.trace g.trace →
        Nonempty (AnnulusBetween f g)

end WP.V5.Local.ConformalWitness.AnnulusCandidate
