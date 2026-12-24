import Papers.WP.Proof.Geometry.ActualPositiveCuspDisk.ActualInverse
import Papers.WP.Proof.Geometry.ActualCuspEuclideanArea.MetricArea

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] Classical.propDecidable
namespace WP.V5.Spectral.CuspDiskFunction
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.PositiveCuspDisk WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspEuclideanArea WP.V5.Spectral.CuspPhysicalArea
open WP.V5.Spectral.CuspDisk WP.V5.Spectral.CuspRadialEnergy
open WP.V5.Task2.CriticalMoving Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups _root_.Topology

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

/-- The ORIGINAL quotient function in its actual positive disk chart.
The value at the missing point and outside the disk is zero; no continuity
or H1 property at the center is stipulated by this definition. -/
def diskFunction (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (f:OrbitSurface C.lift.group→ℂ) (w:ℂ):ℂ:=
  if hw:‖w‖≤1 ∧ w≠0 then
    f (((actualPositiveCuspDisk C j e he hes).symm ⟨w,hw⟩).val)
  else 0

lemma diskFunction_center (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (f:OrbitSurface C.lift.group→ℂ):diskFunction C j e he hes f 0=0:=by
  simp [diskFunction]

/-- EVERY original physical point, including the closed waist and all
real angular representatives, is retained with its original function value. -/
theorem diskFunction_physical (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (f:OrbitSurface C.lift.group→ℂ) (theta:ℝ) (u:Ici (0:ℝ)):
    diskFunction C j e he hes f (expPhysical (theta,u.val))=
      f (projectedPhysical C j (uniformHeight e) (theta,u.val)):=by
  let x:=actualCuspPoint C j e he hes (theta:AddCircle (1:ℝ)) u
  let E:=actualPositiveCuspDisk C j e he hes
  have hcoord:expPhysical (theta,u.val)=(E x).val:=by
    rw [expPhysical_eq,actual_positive_disk_coordinate]
  rw [hcoord]
  unfold diskFunction
  rw [dite_eq_left (E x).property]
  change f (E.symm (E x)).val=_
  rw [E.symm_apply_apply]
  exact congrArg f (actual_closed_cusp_point_physical C j e he hes theta u)

lemma expPhysical_re_im (z:ℂ):expPhysical (z.re,z.im)=expDisk z:=by
  change expDisk (Complex.measurableEquivRealProd.symm
    (Complex.measurableEquivRealProd z))=expDisk z
  rw [MeasurableEquiv.symm_apply_apply]

/-- Exact quotient-function pullback, before any derivative or energy
comparison. The SL frame and affine height are the original source data. -/
theorem diskFunction_exponential (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e<1/4)
    (f:OrbitSurface C.lift.group→ℂ) (z:ℂ) (hz:0≤z.im):
    diskFunction C j e he hes f (expDisk z)=
      frameLift C.lift.group f (C.atlas.scaling j) (z+(uniformHeight e:ℂ)*Complex.I):=by
  rw [←expPhysical_re_im z,diskFunction_physical C j e he hes f z.re ⟨z.im,hz⟩]
  change f (OrbitSurface.projection C.lift.group
    (C.atlas.scaling j • physicalPoint (uniformHeight e) (z.re,z.im)))=_
  rw [←frameLift_physical C.lift.group f (C.atlas.scaling j) (uniformHeight e) (z.re,z.im)]
  congr 1
  apply Complex.ext <;> simp [physicalCoordinate]
  ring

end WP.V5.Spectral.CuspDiskFunction
