import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian
import Papers.WP.Proof.Geometry.ActualPointedStableConicBaseChange

/-! Rational component stability as well as the original prestable object
survives genuine arbitrary base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ComponentStability

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T : Scheme.{0}} {n : ℕ}

/-- Base change the original geometrically component-stable family, with
its actual prestable object and actual ordered marks. -/
def cartesianRationalStableFamily (F : PointedRationalStableFamily S n) (f : T ⟶ S) :
    PointedRationalStableFamily T n where
  prestable := cartesianPrestableFamily F.prestable f
  componentStable K _ y := by
    let a := (iteratedCartesianMarkedIso F.prestable.projection f y
      F.prestable.marks F.prestable.section_eq).symm
    exact rationalComponentStable_transport K a.iso _ _ a.marks _ _ a.hom_over
      (F.componentStable K (y ≫ f))

end WP.AlgebraicGeometry.MarkedCurves
