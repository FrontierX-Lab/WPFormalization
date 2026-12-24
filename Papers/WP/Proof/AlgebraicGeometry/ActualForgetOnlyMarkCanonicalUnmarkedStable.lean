import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalUnmarkedPrestable
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNumericalStabilizerFinite

/-! The original canonical image after forgetting the sole marking is stable. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 1) (h : 2 < 2 * g)

private abbrev P := actualForgetOnlyMarkCanonical_unmarkedPrestable s F h

set_option maxRecDepth 5600 in
set_option maxHeartbeats 7700000 in
-- The finiteness argument passes through both original normalization maps.
/-- Finiteness of geometric automorphisms on the same contracted curve follows
from positivity on each retained normalized component. -/
theorem actualForgetOnlyMarkCanonical_finiteGeometricAutomorphisms :
    HasFiniteGeometricAutomorphisms (P s F h) := by
  intro K _ _ y
  let _ : CharZero K := actualPointedPrestableGeometricFibre_charZero y (s ≫ Spec.algebraMap ℚ ℂ)
  let U := pullback F.prestable.projection y
  let V := pullback (P s F h).projection y
  let r := pullback.snd F.prestable.projection y
  let t := pullback.snd (P s F h).projection y
  let B := (P s F h).geometricFibres K y
  let _ : IsReduced U := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : IsReduced V := actualPointedPrestableGeometricFibre_isReduced (P s F h) y
  let _ : AlgebraicGeometry.IsNoetherian U :=
    actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let _ : AlgebraicGeometry.IsNoetherian V :=
    actualPointedPrestableGeometricFibre_isNoetherian (P s F h) y
  let _ : IsProper r := (F.prestable.geometricFibres K y).proper
  let _ : IsProper t := B.proper
  obtain ⟨_, _, e, f, H⟩ :=
    actualForgetOnlyMarkCanonical_unmarkedNormalizedComparison s F h K y
  have hPos := actualUnmarkedNumericalStability_of_normalizedComparison r t e f H
  refine finite_actualNumericallyStableNodalMarkedAutomorphisms t f (fibreMarks (P s F h) y)
    (actualPointedPrestableGeometricFibre_section (P s F h) y) B.nodal B.dimension.le ?_
  intro j
  let a := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (f j))
  let b := actualReducedCurveComponentι (f j)
  let z : Fin 0 → (Spec (CommRingCat.of K) ⟶ V) := Fin.elim0
  have hz : fibreMarks (P s F h) y = z := funext fun i => Fin.elim0 i
  change 2 < 2 * Module.finrank K (nativeStructureCohomology ((a ≫ b) ≫ t) 1) +
    Nat.card (originalNormalizedSpecialPoints t f (fibreMarks (P s F h) y) j)
  rw [Category.assoc, hz]
  exact hPos j

/-- The unmarked stable family is the actual glued canonical image, with the
original projection to the given locally Noetherian complex base. -/
def actualForgetOnlyMarkCanonical_unmarkedStable : StableMarkedCurveFamily S g 0 :=
  ⟨P s F h, actualForgetOnlyMarkCanonical_finiteGeometricAutomorphisms s F h⟩

theorem actualForgetOnlyMarkCanonical_unmarkedStable_projection :
    (actualForgetOnlyMarkCanonical_unmarkedStable s F h).prestable.projection =
      actualForgetOnlyMarkCanonicalAffineGluedProjection s F h := rfl

end WP.AlgebraicGeometry.MarkedCurves
