import Papers.WP.Proof.Critical.PantsClusterWholeInterior
import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.CylinderPI1
import Papers.WP.Proof.External.ShortFullFillingGeometry
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! The sole TYPE-only classical target concerns a fixed standard space. No
actual pants, filling assertion, desired support or orbital formula occurs. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.WaistComplement
open WP.Critical.PantsCluster

/-- Fixed open unit complex disk with the two points plus and minus 1/2 removed. Hatcher's
disk-with-two-holes deformation retract and van Kampen give free pi1 of rank2,
hence noncyclic at every basepoint. No inhabitant is declared here. -/
def FixedOpenPantsPi1Target : Prop :=
  ∀x:GenericPants.openPantsDisk,¬IsCyclic (FundamentalGroup GenericPants.openPantsDisk x)

end WP.V5.Spectral.WaistComplement
