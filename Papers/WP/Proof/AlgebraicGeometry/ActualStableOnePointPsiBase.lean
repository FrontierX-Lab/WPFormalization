import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointComplexCotangentPairing

/-! The actual one-marked genus-one top cotangent pairing. -/

noncomputable section
set_option autoImplicit false

open WP.Geometry.ProjectiveCohomologyComputation
open scoped BigOperators

namespace WP.AlgebraicGeometry.MarkedCurves

/-- On the complex projective coarse line the actual de Rham cup product is commutative. -/
@[instance_reducible]
def complexStableOnePointCohomologyCommRing : CommRing RealProjectiveCohomology where
  __ := (inferInstance : Ring RealProjectiveCohomology)
  mul_comm x y := by
    apply realProjectiveDualNumberEquiv.injective
    simpa only [map_mul] using
      mul_comm (realProjectiveDualNumberEquiv x) (realProjectiveDualNumberEquiv y)

attribute [local instance] complexStableOnePointCohomologyCommRing

/-- There is one original marked cotangent line on the genus-one stable family. -/
def actualStableOnePointCotangentClass (_ : Fin 1) : RealProjectiveCohomology :=
  WeierstrassProjective.markedShortCotangentClass

/-- The genus-one one-marked psi bracket is the top pairing of the original
marked cotangent class with exponent one. -/
theorem actualStableOnePointCotangentPairing_baseOne :
    complexStableOnePointOrbifoldPairing
      (∏ i : Fin 1, (actualStableOnePointCotangentClass i) ^ (1 : ℕ)) = 1 / 24 := by
  simpa only [Fin.prod_univ_one, pow_one, actualStableOnePointCotangentClass] using
    complexStableOnePointCotangentPairing

end WP.AlgebraicGeometry.MarkedCurves
