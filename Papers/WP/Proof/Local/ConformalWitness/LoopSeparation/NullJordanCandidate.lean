import Papers.WP.Proof.Local.ConformalWitness.LoopSeparation.ActualLoops
import Papers.WP.Proof.Geometry.HyperbolicLoops

/-! UNINHABITED ordinary surface-Jordan candidate. Its C0/actual-frontier and
prescribed-parameter dictionary is proposed for independent primary review;
no instance, theorem, admission, positivity or screened-handle result. -/

noncomputable section
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.LoopSeparation

open WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortComplementaryRegionGeometry
open WP.Topology.SimpleLoopPrimitive

/-- Generic null simple C0 loop -> actual embedded closed disk in the SAME
arbitrary discrete/free SL quotient. There is deliberately NO inhabitant. -/
def NullJordanDiskTarget : Prop :=
  ∀ (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (f : ClosedLoop (WP.Geometry.HyperbolicModel.OrbitSurface Gamma)),
    f.Simple → basedClass f = 1 → Nonempty (DiskBoundedBy f)

end WP.V5.Local.ConformalWitness.LoopSeparation
