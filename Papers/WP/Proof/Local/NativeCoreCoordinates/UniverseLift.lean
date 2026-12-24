import Papers.WP.Proof.Local.NativeCoreCoordinates.FiniteCut
import Papers.WP.Proof.Geometry.IntrinsicUniverseLift.Surface

/-! Preserve the actual core coordinates through the existing true
universe lift used by original-source cut pieces. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.NativeCoordinates
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedSource
open WP.External.HyperbolicPacking WP.V5.Stage1

/-- All original covering coordinates and FULL area survive the actual
ULift factory. No new geometric or measure equality is a premise. -/
def liftCoreCoordinates {S:QuotientSurface.{0}} {Gamma:SurfaceGroup}
    (C:CoreCoordinateRealization S Gamma) :
    CoreCoordinateRealization (IntrinsicULift.liftSurface.{u} S) Gamma where
  geometry:=C.geometry
  core_measurable:=C.core_measurable
  coordinate:=C.coordinate
  group_eq:=C.group_eq
  domain_eq:=C.domain_eq
  point:=C.point.trans (IntrinsicULift.pointEquiv.{u} S.Point).symm.toEquiv
  point_isometry:=by
    let :=metricSpaceFromSpecification Gamma C.geometry
    exact (IntrinsicULift.pointEquiv.{u} S.Point).symm.isometry_toFun.comp C.point_isometry
  point_projection:=by
    intro z hz
    change ULift.up (C.point ⟨projection Gamma z,⟨z,hz,rfl⟩⟩)=ULift.up (S.project (C.coordinate • z))
    exact congrArg ULift.up (C.point_projection z hz)
  area_preserving:=by
    change MeasurePreserving (ULift.up ∘ C.point) (coreArea Gamma) (S.area.map ULift.up)
    exact (measurable_up.measurePreserving S.area).comp C.area_preserving
end WP.V5.NativeCoordinates
