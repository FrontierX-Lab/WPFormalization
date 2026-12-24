import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalMarkedGenus
import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalMarkedConnected
import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalMarkedReduced
import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalCanonicalSmoothMark

/-! The entire original expanded universal curve is genuinely one-pointed prestable. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated]
  {g : ℕ} (F : StableMarkedCurveFamily S g 0)

/-- The literal original diagonal expansion with its actual whole canonical
mark is a genus-`g` one-pointed prestable family on the entire original point base. -/
def stableUnpointedUniversalPointedPrestableFamily :
    PointedPrestableFamily F.prestable.curve g 1 where
  curve := stableUnpointedUniversalDiagonalProj F
  projection := stableUnpointedUniversalDiagonalProj_toNewPoint F
  proper := stableUnpointedUniversalDiagonalProj_toNewPoint_isProper F
  flat := stableUnpointedUniversalMarkedProjection_flat F
  lfp := stableUnpointedUniversalMarkedProjection_locallyOfFinitePresentation F
  connected := stableUnpointedUniversalMarkedProjection_geometricallyConnected F
  reduced := stableUnpointedUniversalMarkedProjection_geometricallyReduced F
  geometricFibres K _ t := stableUnpointedUniversalMarkedFieldFibre F K t
  marks := fun _ => stableUnpointedUniversalCanonicalMark F
  section_eq := fun _ => stableUnpointedUniversalCanonicalMark_section F
  disjoint := fun _ _ h => (h (Subsingleton.elim _ _)).elim
  smoothMarks := fun _ => stableUnpointedUniversalCanonicalSmoothNeighbourhood F

end WP.AlgebraicGeometry.MarkedCurves
