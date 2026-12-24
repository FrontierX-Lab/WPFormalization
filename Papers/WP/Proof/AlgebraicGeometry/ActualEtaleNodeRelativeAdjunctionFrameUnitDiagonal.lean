import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeRelativeAdjunctionFrameUnits

/-! On the actual repeated node chart the affine transition is the identity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.UniversalSmoothing

private abbrev A (C : Type) [CommRing C] (a : C) := NodeTensor.CoordinateRing C a
local instance etaleNodeFrameDiagonalRing (C : Type) [CommRing C] (a : C) : CommRing (A C a) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing C a))

/-- The diagonal transition on the same actual node chart is the unit one. -/
theorem actualEtaleNodeGroundAdjunctionFrameUnit_diag
    (R C B : Type) [CommRing R] [CommRing C] [CommRing B] [Algebra R C] [Algebra C B]
    [Algebra R B] [IsScalarTower R C B] [Algebra.FormallyEtale R C]
    (a : C) [Algebra (A C a) B] [IsScalarTower C (A C a) B] [Algebra.Etale (A C a) B] :
    actualEtaleNodeGroundAdjunctionFrameUnit R C C B a a = 1 := by
  let u := actualEtaleNodeGroundAdjunctionFrameUnit R C C B a a
  have hu : u = u * u := actualEtaleNodeGroundAdjunctionFrameUnit_cocycle R C C B a a C a
  change u = 1
  calc
    u = u⁻¹ * (u * u) := by simp
    _ = u⁻¹ * u := congrArg (fun w => u⁻¹ * w) hu.symm
    _ = 1 := inv_mul_cancel u

end WP.AlgebraicGeometry.UniversalSmoothing
