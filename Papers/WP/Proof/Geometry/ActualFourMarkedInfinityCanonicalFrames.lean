import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalModuleFrame
import Papers.WP.Proof.Geometry.Node.OriginalMarkedCartierCharts
import Papers.WP.Proof.Geometry.Node.ScalarFibreRelativeDimension
import Mathlib.RingTheory.Kaehler.Polynomial

/-! The two original infinity charts carry the actual smooth relative
canonical module and the original polynomial differential as its frame. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory KaehlerDifferential Polynomial
open WP.AlgebraicGeometry.MarkedCurves WP.Geometry.OriginalMarkedCartier

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

private abbrev S := markedBaseRing K

private abbrev canonicalProjection :=
  ProjectiveMarkedSmoothing.structureMorphism K ≫ (markedBaseIso K).hom

/-- The actual relative canonical module on an original infinity chart
is the polynomial Kähler module for the same affine projection. -/
def actualFourMarkedInfinityCanonicalFrame (b : Bool)
    (x : ProjectiveMarkedSmoothing.Family K) (hx : x ∈ Set.range (markedPolynomialChart K b)) :
    ActualRelativeCanonicalModuleFrame (canonicalProjection K) x where
  ring := CommRingCat.of (Polynomial (S K))
  ground := inferInstance
  toOriginal := markedPolynomialChart K b
  openImmersion := markedPolynomialChart_open K b
  point := hx
  projection_eq := by
    rw [← Category.assoc, markedPolynomialChart_ground, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  line := .smooth (ScalarFibreGeometry.polynomialGround_relativeDimension_one (S K))
  frame := (polynomialEquiv (S K)).symm

/-- In the original polynomial frame the coefficient of the genuine
fundamental differential of the chart coordinate is one. -/
theorem actualFourMarkedInfinityCanonicalFrame_D_X (b : Bool)
    (x : ProjectiveMarkedSmoothing.Family K) (hx : x ∈ Set.range (markedPolynomialChart K b)) :
    let F := actualFourMarkedInfinityCanonicalFrame K b x hx
    letI : Algebra (S K) F.ring := F.ground
    F.frame.symm (F.line.fundamental (D (S K) (Polynomial (S K)) X)) = 1 := by
  change polynomialEquiv (S K) (D (S K) (Polynomial (S K)) X) = 1
  rw [polynomialEquiv_D, derivative_X]

/-- The original middle-chart orientation changes the sign of the
polynomial frame on the Y chart. -/
def actualFourMarkedInfinityCanonicalOrientedFrame (b : Bool)
    (x : ProjectiveMarkedSmoothing.Family K) (hx : x ∈ Set.range (markedPolynomialChart K b)) :
    ActualRelativeCanonicalModuleFrame (canonicalProjection K) x :=
  let F := actualFourMarkedInfinityCanonicalFrame K b x hx
  { F with
    frame := if b then
      (LinearEquiv.neg F.ring : F.ring ≃ₗ[F.ring] F.ring) ≪≫ₗ F.frame
    else F.frame }

/-- The oriented original X and Y frames read their polynomial
differentials with the two prescribed signs. -/
theorem actualFourMarkedInfinityCanonicalOrientedFrame_D_X (b : Bool)
    (x : ProjectiveMarkedSmoothing.Family K)
    (hx : x ∈ Set.range (markedPolynomialChart K b)) :
    let F := actualFourMarkedInfinityCanonicalOrientedFrame K b x hx
    letI : Algebra (S K) F.ring := F.ground
    F.frame.symm (F.line.fundamental (D (S K) (Polynomial (S K)) X)) = if b then -1 else 1 := by
  cases b
  · exact actualFourMarkedInfinityCanonicalFrame_D_X K false x hx
  · change -(polynomialEquiv (S K) (D (S K) (Polynomial (S K)) X)) = -1
    rw [polynomialEquiv_D, derivative_X]

end WP.Geometry.GlobalConormal
