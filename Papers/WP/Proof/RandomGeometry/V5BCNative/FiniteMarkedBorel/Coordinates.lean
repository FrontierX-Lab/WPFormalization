import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteMarkedBorel.Address
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineSource.FullSupport

/-! Actual selected-area-point coordinates for EVERY normal finite geometry
source. Group/chart measurability is derived, not a field of the source. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.FiniteMarkedBorel
open MeasureTheory Common VertexRoot FiniteUniformRootMark FiniteAnySidePriorProposal
open WP.V5.Brownian.BC.Geometry CodeCoordinates WP.V5.Local WP.V5.Local.Representation

abbrev StrictMarkedCode := {q : MarkedCode // StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2}

theorem measurableSet_strictMarkedCode :
    MeasurableSet {q : MarkedCode | StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2} :=
  (SourceConstruction.measurableSet_finiteStrict 0).preimage measurable_forgetMark

def markedRealization (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    DevelopingRealization (.inl (forgetMark q.val)) :=
  (F.realize ⟨forgetMark q.val,q.property⟩).geometry

def markedGroup (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) : SurfaceGroup :=
  actualGroup (markedRealization F q).atlas (markedRealization F q).holonomy

def developedPoint (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) : ℍ :=
  (markedRealization F q).atlas.chart (finiteMarkedVertex q.val) • q.val.2.2.2.2.val

@[fun_prop] theorem measurable_markedGroup (F : ClassicalFiniteGeometrySource) :
    Measurable (markedGroup F) :=
  measurable_actualRealizationGroup_family
    (fun q : StrictMarkedCode => (Sum.inl (forgetMark q.val) : Code))
    (measurable_inl.comp (measurable_forgetMark.comp measurable_subtype_coe))
    (markedRealization F)

@[fun_prop] theorem measurable_developedPoint (F : ClassicalFiniteGeometrySource) :
    Measurable (developedPoint F) :=
  measurable_actual_developed_point_family
    (fun q : StrictMarkedCode => (Sum.inl (forgetMark q.val) : Code))
    (measurable_inl.comp (measurable_forgetMark.comp measurable_subtype_coe))
    (fun q => (markedRealization F q).atlas) (fun q => finiteMarkedVertex q.val)
    (measurable_markedAddress.comp measurable_subtype_coe)
    (fun q => q.val.2.2.2.2.val) (measurable_markedPoint.comp measurable_subtype_coe)

def markedCoordinates (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) : SurfaceGroup × ℍ :=
  (markedGroup F q,developedPoint F q)

@[fun_prop] theorem measurable_markedCoordinates (F : ClassicalFiniteGeometrySource) :
    Measurable (markedCoordinates F) :=
  (measurable_markedGroup F).prodMk (measurable_developedPoint F)

def markedRootedSurface (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) : SurfaceGroup :=
  WP.V5.Local.TupleIntegral.reframedSurface (markedGroup F q) (modelFrame (developedPoint F q,0))

@[fun_prop] theorem measurable_markedRootedSurface (F : ClassicalFiniteGeometrySource) :
    Measurable (markedRootedSurface F) :=
  WP.V5.Local.SurfaceRooting.measurable_reframedSurface.comp
    ((measurable_markedGroup F).prodMk
      (continuous_modelFrame.measurable.comp ((measurable_developedPoint F).prodMk measurable_const)))

end WP.V5.Brownian.BC.FiniteMarkedBorel
