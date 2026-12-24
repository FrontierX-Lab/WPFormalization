import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeContractionCoordinateLocalIso

/-! The two actual contractions on the coefficient normal form of the original affine node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open Polynomial WP.Geometry.NodeAlgebra

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)

local instance basisNodeCommRing (a : B) : CommRing (NodeTensor.CoordinateRing B a) :=
  Ideal.Quotient.commRing (NodeTensor.equationIdeal B a)

local instance basisNodeAlgebra (a : B) : Algebra B (NodeTensor.CoordinateRing B a) :=
  inferInstanceAs (Algebra B (Polynomial (Polynomial B) ⧸ NodeTensor.equationIdeal B a))

private theorem nodeBasis_nonnegative (a : B) (n : ℕ) :
    NodeLaurent.nodeBasis B a (n : ℤ) = branchCoordinate a false ^ n := by
  rw [NodeLaurent.nodeBasis_apply, NodeLaurent.axisMonomial_nat, map_pow]
  rfl

private theorem nodeBasis_nonpositive (a : B) (n : ℕ) :
    NodeLaurent.nodeBasis B a (-(n : ℤ)) = branchCoordinate a true ^ n := by
  rw [NodeLaurent.nodeBasis_apply, NodeLaurent.axisMonomial_neg_nat, map_pow]
  rfl

/-- In the first affine chart, the original positive coordinates are scaled by powers
of the first marking parameter, and the negative coordinates are preserved. -/
theorem contractLeft_nodeBasis (n : ℕ) :
    contractLeft u v (NodeLaurent.nodeBasis B (u * v) (n : ℤ)) =
      u ^ n • NodeLaurent.nodeBasis B v (n : ℤ) ∧
    contractLeft u v (NodeLaurent.nodeBasis B (u * v) (-(n : ℤ))) =
      NodeLaurent.nodeBasis B v (-(n : ℤ)) := by
  constructor
  · rw [nodeBasis_nonnegative, nodeBasis_nonnegative, map_pow,
      (contractionChart_branchCoordinates u v).1]
    let a : NodeTensor.CoordinateRing B v := algebraMap B (NodeTensor.CoordinateRing B v) u
    let t : NodeTensor.CoordinateRing B v := branchCoordinate v false
    change (a * t) ^ n = u ^ n • t ^ n
    rw [mul_pow, Algebra.smul_def, map_pow]
  · rw [nodeBasis_nonpositive, nodeBasis_nonpositive, map_pow,
      (contractionChart_branchCoordinates u v).2.1]

/-- In the second affine chart, the original positive coordinates are preserved,
and the negative coordinates are scaled by powers of the second marking parameter. -/
theorem contractRight_nodeBasis (n : ℕ) :
    contractRight u v (NodeLaurent.nodeBasis B (u * v) (n : ℤ)) =
      NodeLaurent.nodeBasis B u (n : ℤ) ∧
    contractRight u v (NodeLaurent.nodeBasis B (u * v) (-(n : ℤ))) =
      v ^ n • NodeLaurent.nodeBasis B u (-(n : ℤ)) := by
  constructor
  · rw [nodeBasis_nonnegative, nodeBasis_nonnegative, map_pow,
      (contractionChart_branchCoordinates u v).2.2.1]
  · rw [nodeBasis_nonpositive, nodeBasis_nonpositive, map_pow,
      (contractionChart_branchCoordinates u v).2.2.2]
    let a : NodeTensor.CoordinateRing B u := algebraMap B (NodeTensor.CoordinateRing B u) v
    let t : NodeTensor.CoordinateRing B u := branchCoordinate u true
    change (a * t) ^ n = v ^ n • t ^ n
    rw [mul_pow, Algebra.smul_def, map_pow]

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
