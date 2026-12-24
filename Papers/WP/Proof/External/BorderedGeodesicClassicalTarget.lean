import Papers.WP.Proof.External.ShortBorderedPeripheralGeometry

/-! Uninhabited TYPE-only ordinary geometry proposal. The intrinsic interior
is explicitly nonempty. No pants, carrier, cut, recording, budget, count or
probabilistic statement is an output. No inhabitant or sorry is declared. -/
noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Proposals.BorderedGeodesic
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry

/-- Existing generic ordinary fields on the SAME actual convex quotient,
complete primitive catalogue and full physical boundary catalogue. -/
def GenericBorderedClassicalTarget : Prop :=
  ∀ (B : BorderedGeometry.{u,v}) (R : BoundaryRealization B),
    (intrinsicInterior B).Nonempty →
    PrimitiveBoundaryClassics B R ∧
    Nonempty (BorderedLoopStraighteningClassics B R) ∧
    Nonempty (BorderedPeripheralClassics B R)

end WP.V5.Proposals.BorderedGeodesic
