import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassProjectiveMark

/-! The actual marked and affine charts meet in the homogeneous localization at `Y*Z`. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open HomogeneousLocalization
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type*) [CommRing R] (A B : R)

abbrev markAffineOverlapElement : CoordinateRing R A B := variableClass R A B 1 * variableClass R A B 2
abbrev markAffineOverlapRing := Away (grading R A B) (markAffineOverlapElement R A B)

def markIntoAffineOverlap : chartRing R A B 1 →+* markAffineOverlapRing R A B :=
  awayMap (grading R A B) (variableClass_degree_one R A B 2) rfl

def affineIntoMarkOverlap : chartRing R A B 2 →+* markAffineOverlapRing R A B :=
  awayMap (grading R A B) (variableClass_degree_one R A B 1) (mul_comm _ _)

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
