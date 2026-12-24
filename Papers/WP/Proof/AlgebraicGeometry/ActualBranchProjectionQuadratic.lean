import Papers.WP.Proof.AlgebraicGeometry.ActualBranchProjectionNodeSource

/-! The actual quadratic coordinate supplies a finite dominant projection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra
open NodeLaurent Polynomial IsLocalRing
open SepTree SepTree.AxisChart
open scoped WP.AlgebraicGeometry.UniversalSmoothing.BaseChange

variable {R : Type} [CommRing R] (d : R)

theorem quadratic_finite : (quadraticCoordinate d).toRingHom.Finite := by
  let f := quadraticCoordinate d
  let _ := f.toRingHom.toAlgebra
  let _ : Module R[X] (NodeRing R d) := f.toRingHom.toAlgebra.toModule
  let _ : SMul R[X] (NodeRing R d) := f.toRingHom.toAlgebra.toSMul
  have : IsScalarTower R R[X] (NodeRing R d) :=
    IsScalarTower.of_algebraMap_eq (fun a => (f.commutes a).symm)
  exact node_finite d R[X] X (aeval_X _)

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
