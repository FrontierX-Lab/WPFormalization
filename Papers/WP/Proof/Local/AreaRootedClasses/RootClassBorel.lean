import Papers.WP.Proof.Local.AreaRootedClasses.ReRooting
import Mathlib.Topology.Algebra.ProperAction.Basic

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types true
open Set MeasureTheory Function Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.AreaRootedClasses
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Statements
open WP.V5.Local.SurfaceRooting WP.V5.MeasuredGeometry

/-- The actual quotient topology is Hausdorff from the SAME native metric
specification, using its explicit distance/topology construction. -/
theorem quotient_t2_of_geometry (Gamma : SurfaceGroup) (hGamma : QuotientGeometrySpecification Gamma) :
    T2Space (OrbitSurface Gamma) := by
  rcases hGamma with ⟨hsym,htri,hsep,htop,_hD,_hi,_hs,_ha⟩
  let : MetricSpace (OrbitSurface Gamma) := MetricSpace.ofDistTopology
    (quotientDistance Gamma) (quotientDistance_self Gamma) hsym htri htop
    (fun x y hxy => (hsep x y).mp hxy)
  infer_instance

/-- Whole rooted measured-class rerooting on ONE actual quotient is Borel.
This is derived from the existing ordinary quotientClass dictionary and
actual frame-read Borel, not assumed as another observable field. -/
theorem measurable_quotientClassAt (C : QuotientClassicalGeometry) (Gamma : SurfaceGroup) :
    @Measurable (OrbitSurface Gamma) ProperGHP (borel (OrbitSurface Gamma)) (borel ProperGHP)
      (fun p => toProperGHP (quotientPointedAt C Gamma p)) := by
  let mOriginal : MeasurableSpace (OrbitSurface Gamma) := inferInstance
  let : MeasurableSpace (OrbitSurface Gamma) := mOriginal
  let : SecondCountableTopology (OrbitSurface Gamma) :=
    (isOpenQuotientMap_projection Gamma).secondCountableTopology
  let : T2Space (OrbitSurface Gamma) := quotient_t2_of_geometry Gamma (C.geometry Gamma)
  let : MeasurableSpace.CountablySeparated (OrbitSurface Gamma) := inferInstance
  have hcoord : Measurable (fun z : ℍ => reframedSurface Gamma (modelFrame (z,0))) :=
    (measurable_fixed_coordinateSurface Gamma).comp (measurable_id.prodMk measurable_const)
  have hm := (measurable_quotientClass C).comp hcoord
  change Measurable (fun z : ℍ => quotientClass C (reframedSurface Gamma (modelFrame (z,0)))) at hm
  simp_rw [quotientClass_modelFrame_eq_rootAt] at hm
  exact (Measurable.measurable_comp_iff_of_surjective
    (f := projection Gamma)
    (g := fun p : OrbitSurface Gamma => toProperGHP (quotientPointedAt C Gamma p))
    (measurable_projection Gamma) (projection_surjective Gamma)).mp hm

end WP.V5.Local.AreaRootedClasses
