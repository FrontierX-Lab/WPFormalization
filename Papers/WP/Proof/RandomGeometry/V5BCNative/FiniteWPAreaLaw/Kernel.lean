import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteWPAreaLaw.Conjugacy
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteMarkedBorel.Coordinates
import Papers.WP.Proof.Local.AreaRootedClasses.WPBind

/-! The actual finite code's FULL uniform-area class law. Zero outside the
true strict cell is only a measurable extension, never a fake probability. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Brownian.BC.FiniteWPAreaLaw
open MeasureTheory Set Common SourceConstruction WP.V5.Brownian.BC.Geometry CodeCoordinates
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.AreaRootedClasses WP.V5.MeasuredGeometry

def finiteCofiniteGroup (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) : CofiniteSurfaceGroup :=
  ⟨actualGroup (F.realize t).geometry.atlas (F.realize t).geometry.holonomy,
    finite_realization_cofinite t.val (F.realize t)⟩

theorem measurable_finiteCofiniteGroup (F : ClassicalFiniteGeometrySource) :
    Measurable (finiteCofiniteGroup F) := (measurable_finiteGeometryGroup F).subtype_mk

def finiteKernel (C : WP.V5.Local.Statements.QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) (t : FiniteTree) : Measure ProperGHP := by
  classical
  exact if ht : StrictAdmissible 0 t.1 t.2 then
    surfaceGHPLaw C (finiteCofiniteGroup F ⟨t,ht⟩) else 0

theorem finiteKernel_strict (C : WP.V5.Local.Statements.QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    finiteKernel C F t.val=surfaceGHPLaw C (finiteCofiniteGroup F t) := by
  rw [finiteKernel,dite_eq_left t.property]

theorem finiteKernel_nonstrict (C : WP.V5.Local.Statements.QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) (t : FiniteTree) (ht : ¬StrictAdmissible 0 t.1 t.2) :
    finiteKernel C F t=0 := by
  rw [finiteKernel,dite_eq_right ht]

theorem measurable_finiteKernel (C : WP.V5.Local.Statements.QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) : Measurable (finiteKernel C F) := by
  classical
  exact ((measurable_surfaceGHPLaw C).comp (measurable_finiteCofiniteGroup F)).dite
    measurable_const (measurableSet_finiteStrict 0)

end WP.V5.Brownian.BC.FiniteWPAreaLaw
