import Papers.WP.Proof.Local.AreaRootedClasses.RootClassBorel
import Papers.WP.Proof.Geometry.ProperMeasuredZero.Restrictions

/-! Fixed-surface ball rerooting from the actual frame conjugator. The ambient
metric and full restricted area are transported before taking the compact class. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory Function Topology
open scoped UpperHalfPlane MatrixGroups NNReal
namespace WP.V5.Local.AreaRootedBalls
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Statements
open WP.V5.Local.SurfaceRooting WP.V5.Local.AreaRootedClasses WP.V5.MeasuredGeometry

theorem quotientBall_modelFrame_eq_rootAt (C : QuotientClassicalGeometry)
    (Gamma : SurfaceGroup) (p : ℍ × ℝ) (r : ℝ≥0) :
    quotientBall C (reframedSurface Gamma (modelFrame p)) r =
      quotientBallAt C Gamma (projection Gamma p.1) r := by
  have h := rootedMeasuredIsometry_reframed C Gamma (modelFrame p)
  rw [modelFrame_smul_I] at h
  exact (Quot.sound (r := fun X Y : CompactPointedMeasured =>
    RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured)
    (ProperZero.measured_closedBall h r)).symm

theorem measurable_quotientBallAt_proved (C : QuotientClassicalGeometry)
    (Gamma : SurfaceGroup) (r : ℝ≥0) :
    Measurable (fun p : OrbitSurface Gamma => quotientBallAt C Gamma p r) := by
  let : SecondCountableTopology (OrbitSurface Gamma) :=
    (isOpenQuotientMap_projection Gamma).secondCountableTopology
  let : T2Space (OrbitSurface Gamma) := quotient_t2_of_geometry Gamma (C.geometry Gamma)
  let : MeasurableSpace.CountablySeparated (OrbitSurface Gamma) := inferInstance
  have hcoord : Measurable (fun z : ℍ => reframedSurface Gamma (modelFrame (z,0))) :=
    (measurable_fixed_coordinateSurface Gamma).comp (measurable_id.prodMk measurable_const)
  have hm := (measurable_quotientBall C r).comp hcoord
  change Measurable (fun z : ℍ => quotientBall C (reframedSurface Gamma (modelFrame (z,0))) r) at hm
  simp_rw [quotientBall_modelFrame_eq_rootAt] at hm
  exact (Measurable.measurable_comp_iff_of_surjective
    (f := projection Gamma)
    (g := fun p : OrbitSurface Gamma => quotientBallAt C Gamma p r)
    (measurable_projection Gamma) (projection_surjective Gamma)).mp hm

end WP.V5.Local.AreaRootedBalls
